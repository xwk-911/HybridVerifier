#!/usr/bin/env python3
"""Check archived branch/NL contradiction without changing the core Audit.
Compile against an already checked core, then use the independent kernel.
"""
import argparse,hashlib,json,os,subprocess
from pathlib import Path
HERE=Path(__file__).resolve().parent

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--core',type=Path,default=HERE.parent/'coq');p.add_argument('--workspace',type=Path,default=HERE.parents[1]);p.add_argument('--output',type=Path,required=True);a=p.parse_args()
 core=a.core.resolve();root=a.workspace.resolve();out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
 assert not (out/'receipt.json').exists(),'Do not silently replace completed evidence'
 flags=['-Q',str(core),'HybridQCP','-Q',str(HERE),'UpdaterQuality']
 command=['coqc',*flags,str(HERE/'BranchCurrentness.v')]
 run=subprocess.run(command,cwd=root,env={**os.environ,'QCP_WORKSPACE':str(root)},capture_output=True,text=True)
 text=run.stdout+run.stderr;(out/'coqc.log').write_text(text)
 assert run.returncode==0 and text.count('Closed under the global context')==9 and '\nAxioms:' not in text,'Inspect coqc.log'
 check=['coqchk','-silent',*flags,'UpdaterQuality.BranchCurrentness']
 run=subprocess.run(check,cwd=root,capture_output=True,text=True);(out/'coqchk.log').write_text(run.stdout+run.stderr)
 assert run.returncode==0,'Inspect coqchk.log'
 paths=[HERE/'BranchCurrentness.v',HERE/'BranchCurrentness.vo',Path(__file__),out/'coqc.log',out/'coqchk.log']+sorted(core.glob('*.v'))+sorted(core.glob('*.vo'))
 hashes={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}
 receipt=dict(status='passed',closed_checks=9,coqc_returncode=0,coqchk_returncode=0,compile_command=command,independent_checker_command=check,sha256=hashes,scope='Satisfiable typed null-local slice, invalid nonnull goal/atom, call-frame null preservation and actual SourceExec false branch. English meaning and native names/layout/frame are separately reviewed; no proof that all native executions or model text satisfy this abstraction. No new source rule/axiom/admission.')
 (out/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print('PASS:9 closed BranchCurrentness checks and independent coqchk')
if __name__=='__main__':main()
