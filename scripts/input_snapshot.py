"""Validate the native read snapshot; it is input evidence, not an execution cache."""
from __future__ import annotations

import hashlib
from contextlib import contextmanager
import os
from pathlib import Path
import stat
import struct

from hybrid_update_protocol import content_hash


class NonRegularInput(OSError):
    pass


@contextmanager
def regular_input(path):
    # Newly appearing FIFOs/devices must not hang dependency validation.
    descriptor=os.open(path,os.O_RDONLY|getattr(os,'O_NONBLOCK',0))
    with os.fdopen(descriptor,'rb') as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise NonRegularInput('Input dependency is no longer a regular file')
        yield stream


def lookup_inventory(folder: Path, files: list[dict]) -> tuple[list[dict], str, int] | None:
    path=folder/'lookups.bin'
    if not path.exists():return None # Original v1 captures remain inspectable.
    data=path.read_bytes()
    if data[:8] not in {b'QCPDEP1\n',b'QCPDEP2\n'}:
        raise ValueError('Invalid native lookup manifest header')
    version=2 if data.startswith(b'QCPDEP2\n') else 1
    offset=8;entries=[];seen=set();captured={e['path'] for e in files}
    def read_text(allow_empty=False):
        nonlocal offset
        if len(data)-offset<4:raise ValueError('Truncated input lookup length')
        size,=struct.unpack_from('<I',data,offset);offset+=4
        if size>1024*1024 or (not allow_empty and not size) or len(data)-offset<size:
            raise ValueError('Invalid input lookup length')
        raw=data[offset:offset+size];offset+=size
        if b'\0' in raw:raise ValueError('NUL in input lookup')
        return raw.decode()
    while offset<len(data):
        operation='open'
        if version==2:
            kind=data[offset];offset+=1
            if kind not in {0,1}:raise ValueError('Invalid input lookup operation')
            operation='resolve' if kind else 'open'
        requested=read_text();resolved=read_text(allow_empty=True)
        key=(requested,operation)
        if (not Path(requested).is_absolute() or key in seen
                or (resolved and (not Path(resolved).is_absolute()
                    or (operation=='open' and resolved not in captured)))):
            raise ValueError('Duplicate, relative or uncaptured input lookup')
        seen.add(key)
        entries.append({'requested':requested,'resolved':resolved or None,
                        **({'operation':operation} if version==2 else {})})
    if not entries:raise ValueError('Input preflight captured no lookups')
    return entries,hashlib.sha256(data).hexdigest(),version


def inventory(folder: Path) -> dict:
    data=(folder/'paths.bin').read_bytes()
    if data[:8] not in {b'QCPINP1\n',b'QCPINP2\n'}:
        raise ValueError('Invalid native input snapshot header')
    offset=8; entries=[]; seen=set()
    while offset<len(data):
        if len(data)-offset<4:
            raise ValueError('Truncated input snapshot path length')
        size,=struct.unpack_from('<I',data,offset);offset+=4
        if not 0<size<=1024*1024 or len(data)-offset<size:
            raise ValueError('Invalid input snapshot path length')
        path=Path(data[offset:offset+size].decode());offset+=size
        if not path.is_absolute() or str(path) in seen:
            raise ValueError('Duplicate or relative input snapshot path')
        seen.add(str(path))
        snapshot=f'{len(entries):08d}.input';raw=(folder/snapshot).read_bytes()
        entries.append({'path':str(path),'snapshot':snapshot,'bytes':len(raw),
                        'sha256':hashlib.sha256(raw).hexdigest()})
    if not entries:
        raise ValueError('Input preflight captured no files')
    bound={'schema':'qcp.input-snapshot.v1','files':entries,
           'paths_sha256':hashlib.sha256(data).hexdigest()}
    lookups=lookup_inventory(folder,entries)
    if data.startswith(b'QCPINP2\n') and (lookups is None or lookups[2]!=2):
        raise ValueError('Input snapshot requires its frozen lookup manifest')
    if lookups is not None:
        bound.update(schema='qcp.input-snapshot.v2',lookups=lookups[0],lookups_sha256=lookups[1])
        if lookups[2]==2:bound['lookups_version']=2
    return {**bound,'sha256':content_hash(bound)}


def changes(folder: Path, expected: dict) -> list[str]:
    """Check both current originals and the captured bytes, including deletions."""
    failures=[]
    try:
        if inventory(folder)!=expected:
            failures.append('snapshot_inventory')
    except (OSError,ValueError,UnicodeError):
        failures.append('snapshot_inventory')
    for entry in expected['files']:
        try:
            with regular_input(entry['path']) as stream:
                raw=stream.read(entry['bytes']+1)
            if len(raw)!=entry['bytes'] or hashlib.sha256(raw).hexdigest()!=entry['sha256']:
                failures.append(entry['path'])
        except OSError:
            failures.append(entry['path'])
    for lookup in expected.get('lookups',[]):
        try:
            requested=Path(lookup['requested'])
            resolved=str(requested.resolve(strict=True))
            # A resolved but unreadable path is still a failed native probe.
            if lookup.get('operation','open')=='open':
                with regular_input(requested) as stream:stream.read(1)
        except NonRegularInput:
            pass # Its canonical path differs from a formerly missing probe.
        except (OSError,RuntimeError):
            resolved=None
        if resolved!=lookup['resolved']:
            failures.append('lookup:'+lookup['requested'])
    return failures
