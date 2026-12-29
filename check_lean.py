"""Build in a fresh directory and replay every listed declaration."""
from pathlib import Path
from contextlib import nullcontext
from tempfile import TemporaryDirectory
import subprocess
import shutil
import os
import re
import json
import hashlib

HERE = Path(__file__).resolve().parent
MODULES = ('HarmonicBounds', 'HarmonicCertificates', 'ReadExample')


def check(guard=nullcontext):
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=tmp)
        flags = 0x4000 if os.name == 'nt' else 0
        prefix = subprocess.check_output(['lean', '--print-prefix'], cwd=HERE,
                                         env=env, creationflags=flags, text=True).strip()
        bin_dir = Path(prefix).joinpath('bin')

        def run(app, *args, capture=subprocess.PIPE):
            exe = bin_dir.joinpath(app+('.exe' if os.name == 'nt' else ''))
            proc = subprocess.run([str(exe), *args], cwd=out, env=env,
                                  creationflags=flags, stdout=capture, check=True)
            return (proc.stdout or b'').decode('utf8')

        version = run('lean', '--version')
        if 'version 4.37.1,' not in version:
            raise RuntimeError(version)
        print(version.strip(), flush=True)
        cfg = json.loads(HERE.joinpath('nanoda.json').read_text('utf8'))
        if cfg['permitted_axioms'] or not cfg['unpermitted_axiom_hard_error']:
            raise ValueError('Unexpected axiom configuration')
        shutil.copy(HERE.joinpath('nanoda.json'), out)
        for module in MODULES:
            src = HERE.joinpath(module+'.lean')
            shutil.copy(src, out)
            names = re.findall(r'^#print axioms (\w+)$', src.read_text('utf8'), re.M)
            with guard(module):
                output = run('lean', '-j1', '-DwarningAsError=true', '-o',
                             module+'.olean', module+'.lean')
            for name in names:
                if f"'{module}.{name}' does not depend on any axioms" not in output:
                    raise RuntimeError(name)
            if not names or 'depends on axioms:' in output:
                raise ValueError(output)
            run('leanchecker', '--fresh', module)
            exported = out.joinpath('proof.ndjson')
            with exported.open('wb') as f:
                run('leanexport', module, '--', *(module+'.'+s for s in names), capture=f)
            run('leanchecker', '--from-export', exported.name)
            proof = run('nanoda_bin', 'nanoda.json')
            if 'with no errors' not in proof:
                raise RuntimeError(proof)
            sha = hashlib.sha256(out.joinpath(module+'.olean').read_bytes()).hexdigest()
            print(module, len(names), 'axioms=[]', sha, proof.strip(), flush=True)


if __name__ == '__main__':
    check()
