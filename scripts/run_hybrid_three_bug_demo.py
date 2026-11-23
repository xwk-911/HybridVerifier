#!/usr/bin/env python3
"""Refresh paired demo evidence and exact source links. Offline by default.
--real-updater sends the example/state to the command configured in updater.json.
"""
from pathlib import Path
import argparse,hashlib,json,os,re,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[1]
CASE=ROOT/'examples/hybrid'
def code(s):return re.sub(r'\s+','',re.sub(r'/\*[\s\S]*?\*/|//[^\n]*','',s))
def formal(s):
 blocks=''.join(re.findall(r'/\*@([\s\S]*?)\*/',s))
 blocks=re.sub(r'&&\s*NL\("(?:\\.|[^"\\])*"\)', '', blocks)
 return re.sub(r'\s+','',blocks)
def line_at(t,p):return t.count('\n',0,p)+1
def ref(p,n):return f'{p.relative_to(ROOT)}:L{n}'
def objects(t):
 dec=json.JSONDecoder()
 for m in re.finditer(r'\{',t):
  try:v,e=dec.raw_decode(t,m.start())
  except ValueError:continue
  if isinstance(v,dict):yield v,m.start(),e

def log_line(t,n,phase,heap=False):
 hs=list(re.finditer(r'^=== .* ===$',t,re.M))
 for i,h in enumerate(hs):
  if f' {phase} statement ' not in h[0] or not re.search(rf':{n}:\d+ ===$',h[0]):continue
  end=hs[i+1].start() if i+1<len(hs) else len(t)
  if not heap:return line_at(t,h.start())
  pos=t.find('OPTIMISTIC_HEAP[\n',h.end(),end)
  if pos>=0:return line_at(t,pos)
 raise AssertionError(f'No {phase} evidence at C line {n}')

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--real-updater',action='store_true');args=ap.parse_args()
 base=ROOT/'out/three_bugs'/('real' if args.real_updater else 'trace')
 env={k:v for k,v in os.environ.items() if not k.startswith('QCP_HYBRID_')}
 env.update(QCP_HYBRID_NL_CHECK='off',QCP_HYBRID_NL_UPDATE='trace')
 if args.real_updater:
  env['QCP_HYBRID_NL_UPDATE']='external'
 sources={a:CASE/f'insertion_sort_three_bugs_{a}.c' for a in ['symbolic','hybrid']}
 assert code(sources['symbolic'].read_text())==code(sources['hybrid'].read_text())
 def without_invariants(text):
  return re.sub(r'/\*@\s*Inv\b[\s\S]*?\*/','',text)
 assert formal(without_invariants(sources['symbolic'].read_text()))==formal(without_invariants(sources['hybrid'].read_text()))
 original=(ROOT/'examples/sll_insert_sort_replaced.c').read_text()
 def top_contract(text):
  tail=text[text.index('struct list * insertion_sort('):]
  return re.sub(r'\s+','',re.search(r'/\*@([\s\S]*?)\*/',tail)[1])
 assert top_contract(sources['symbolic'].read_text())==top_contract(original)
 assert top_contract(sources['hybrid'].read_text())==top_contract(original)
 receipts={}
 for arm,src in sources.items():
  out=base/arm;out.mkdir(parents=True,exist_ok=True)
  snapshot=src.read_text();(out/'input.snapshot.txt').write_text(snapshot)
  cmd=[sys.executable,str(ROOT/'scripts/run_symexec.py'),str(src),'-o',str(out),'--whole-program','--debug-json','--','-I'+str(ROOT/'examples'),'-slp',str(ROOT/'examples'),'SimpleC.EE']
  start=time.monotonic();run=subprocess.run(cmd,cwd=ROOT,env=env,timeout=1200)
  receipts[arm]={'returncode':run.returncode,'elapsed_seconds':time.monotonic()-start,'command':cmd,'input_sha256':hashlib.sha256(snapshot.encode()).hexdigest()}
  (out/'run.json').write_text(json.dumps(receipts[arm],indent=2)+'\n')
 sd=json.loads((base/'symbolic/result.json').read_text());hd=json.loads((base/'hybrid/result.json').read_text())
 assert receipts['symbolic']['returncode']!=0 and receipts['hybrid']['returncode']==0
 assert 'writable memory permission' in str(sd.get('errormessage')) and not hd.get('errormessage')
 hy=sources['hybrid'].read_text().splitlines()
 h1=next(i for i,l in enumerate(hy,1) if l.strip()=='node -> next = * p2;')
 h2=next(i for i,l in enumerate(hy,1) if l.strip()=='int head_value = res->data;')
 ret=min(i for i,l in enumerate(hy,1) if l.strip()=='return res;')
 slog=(base/'symbolic/execution.txt').read_text();hlog=(base/'hybrid/execution.txt').read_text()
 assert 'function=insertion_sort' not in slog
 sy=sources['symbolic'].read_text().splitlines()
 assert sd['errormessage']['line']==next(i for i,l in enumerate(sy,1) if l.strip()=='node -> next = * p2;')
 refs={'H1':ref(base/'hybrid/execution.txt',log_line(hlog,h1,'AFTER',True)),'H2':ref(base/'hybrid/execution.txt',log_line(hlog,h2,'AFTER',True))}
 jt=(base/'hybrid/result.json').read_text();nodes=list(objects(jt))
 native=[(v,a,b) for v,a,b in nodes if v.get('kind')=='return_checker_wit' and v.get('functionName')=='insertion' and 'Znth' in str(v.get('POST'))]
 pure=[(v,a,b) for v,a,b in nodes if v.get('purpose')=='pure-fact' and (v.get('source_location') or {}).get('line')==ret and 'Znth' in str(v.get('POST'))]
 assert native and pure,'Missing strict-ordering return VC / pure-fact'
 for label,n in [('H1',h1),('H2',h2)]:
  assert any(v.get('purpose')=='sl-permission' and (v.get('source_location') or {}).get('line')==n for v,a,b in nodes),label
 refs['P1']=ref(base/'hybrid/result.json',line_at(jt,native[0][1]))
 refs['P1_pure_fact']=ref(base/'hybrid/result.json',line_at(jt,pure[0][1]))
 failure=ref(base/'symbolic/execution.txt',log_line(slog,sd['errormessage']['line'],'BEFORE'))
 et=(base/'symbolic/result.json').read_text();error_ref=ref(base/'symbolic/result.json',line_at(et,et.index('"errormessage"')))
 for arm,src in sources.items():
  before=src.read_text();after=before
  values=refs if arm=='hybrid' else {'H1':failure+'; '+error_ref,'H2':'not reached; compare '+refs['H2'],'P1':'not reached; compare '+refs['P1']}
  for label in ['H1','H2','P1']:
   value=values[label]
   if arm=='hybrid' and label=='P1':value+='; pure-fact '+refs['P1_pure_fact']
   after,n=re.subn(rf'// EVIDENCE_{label}:.*',f'// EVIDENCE_{label}: {value}',after);assert n==1
  assert before.count('\n')==after.count('\n') and code(before)==code(after) and formal(before)==formal(after)
  src.write_text(after);receipts[arm]['annotated_source_sha256']=hashlib.sha256(after.encode()).hexdigest()
 events=[]
 for l in (base/'hybrid/qcp.log.jsonl').read_text().splitlines():
  if l.startswith('QCPLOG\t'):
   try:events.append(json.loads(l.split('\t',1)[1]))
   except ValueError:pass
 summary={'updater':'updater.json' if args.real_updater else 'trace (no model validation)','checker':'off','semantic_verdict':'not automatically certified','receipts':receipts,'feedback_locations':refs,'symbolic_failure':failure,'primary_bug_sites':3,'note':'Branch-specific and supporting obligations are retained; total VC count is not three.','updater_requests_started':sum(e.get('event')=='start' for e in events),'updater_requests_ended':sum(e.get('event')=='end' for e in events),'updater_failed_exits':[e for e in events if e.get('event')=='end' and e.get('text')!='exit 0'],'source_link_patch':'Only ordinary comments changed after capture; source line numbers, executable C and annotations preserved. Exact input: input.snapshot.txt.'}
 (base/'summary.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
if __name__=='__main__':main()
