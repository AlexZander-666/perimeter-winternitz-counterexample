"""Rebuild all local modules with a pinned external Mathlib cache."""
import hashlib, json, os, pathlib, re, subprocess, sys
from time import monotonic
P = pathlib.Path
root = P(__file__).resolve().parent
os.chdir(root)
if not __debug__ or len(sys.argv) != 2:
    raise SystemExit('Use python3 -IB verify.py NEW_DIRECTORY')
out = P(sys.argv[1]).resolve()
out.mkdir(mode=0o700)
env = dict(os.environ, LEAN_NUM_THREADS='1', OMP_NUM_THREADS='1',
           OPENBLAS_NUM_THREADS='1', TMPDIR=str(out), LEAN_PATH=str(out))
pkg = P(os.environ.get('PKGS', 'formal/.lake/packages')).resolve()
def run(*args, data=None, reject=False, log=None):
    p = subprocess.run(args, env=env, cwd='formal', input=data,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if log:
        (out/log).write_bytes(p.stdout)
    if (p.returncode != 0) != reject:
        raise RuntimeError((args,p.returncode,p.stdout.decode()[:1800]))
    return p.stdout
def digest(b):
    return hashlib.sha256(b).hexdigest()
pins = {}
for dep in json.loads(P('formal/lake-manifest.json').read_text())['packages']:
    name = dep['name']
    location = pkg/name
    git = ['git','--no-optional-locks','-C',str(location)]
    pin = run(*git,'rev-parse','HEAD').decode().strip()
    assert pin == dep['rev'] and not run(*git,'status','--porcelain','-uno'), name
    pins[name] = pin
    lib = location/'.lake/build/lib/lean'
    if lib.is_dir():
        env['LEAN_PATH'] += os.pathsep+str(lib)
(out/'pins.json').write_text(json.dumps(pins,sort_keys=True,indent=2)+'\n')
print(run('lean','--version').decode().strip(),flush=True)
assert 'version 4.33.1,' in run('lean','--version').decode()
for case in ['first','geometry']:
    result = run(sys.executable,'-IB','../'+case+'.py',log=case+'.log')
    assert result == P(case.upper()+'.out').read_bytes()
    print(case,'byte match')
modules = ['Winternitz','Contract','Audit']
assert set(modules)=={p.stem for p in P('formal').glob('*.lean')}
lean = ['lean','-j1','-DwarningAsError=true']
for m in modules:
    start = monotonic()
    b = run(*lean,'-o',str(out/(m+'.olean')),m+'.lean',log=m+'.log')
    print('lean -j1 -DwarningAsError=true',m,'exit 0',round(monotonic()-start,3),'s',flush=True)
    if m!='Audit': assert not b
audit = (out/'Audit.log').read_bytes()
expected = P('expected.txt').read_bytes()
assert audit==expected
assert b'counterexample : '+ '¬Claim'.encode() in audit
assert audit.replace('counterexample : ¬Claim'.encode(),b'counterexample : True')!=expected
names = re.findall(r'^(?:lemma|theorem|def|abbrev) (\w+)',P('formal/Winternitz.lean').read_text(),re.M)
found = re.findall(r"'Winternitz\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",audit.decode())
assert len(names)==len(set(names))==50 and names==[n for n,_ in found]
assert all({t.strip() for t in a.split(',')}=={'propext','Quot.sound','Classical.choice'} for _,a in found)
print('All 50 type and axiom records match the baseline byte for byte. Changed type rejected.')
extra = run(*lean,'--stdin',data=b"""import Contract
#print Canonical.Refutation
#print axioms Canonical.Refutation
#print Canonical.Witness
#print axioms Canonical.Witness
example : Canonical.Refutation := Winternitz.counterexample
example : Canonical.Witness := Winternitz.witness
#print axioms Winternitz.counterexample
#print axioms Winternitz.witness
""",log='targets.log')
assert extra.count(b'depends on axioms: [propext, Classical.choice, Quot.sound]')==4
control = P('formal/Audit.lean').read_text().split('#print')[0]
for key,old,new in [('threshold','(3/10 : ℝ)','(1/4 : ℝ)'),
                    ('chord','frontier S ∩ {p | a * p.fst + b * p.snd ≤ c}','frontier (S ∩ {p | a * p.fst + b * p.snd ≤ c})'),
                    ('centroid','∫ p in S, p.fst','∫ p in S, p.snd')]:
    assert control.count(old)==1
    bad=control.replace(old,new).encode()
    error=run(*lean,'--stdin',data=bad,reject=True,log=key+'.log')
    assert re.search(rb'Type mismatch\s+(?:Winternitz\.)?counterexample\s+has type',error)
    print('expected type mismatch',key,flush=True)
with (out/'kernel.log').open('xb') as f:
    for m in modules:
        b=run('leanchecker','-v',m)
        assert b.strip()==('replaying '+m).encode(),b
        f.write(b)
        print('leanchecker -v',m,'exit 0',flush=True)
print('audit SHA256',digest(audit))
