"""Regenerate and independently check the exact public proof closure.

Requires the pinned Lean environment and separately built lean4export/nanoda.
Alternatively, pass --existing-export to recheck a supplied NDJSON(.gz).
No unsupported axiom or compiler-trust axiom is permitted.
"""
from pathlib import Path
import argparse,csv,gzip,hashlib,json,shutil,subprocess,time

ROOT=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser()
p.add_argument('--exporter',type=Path)
p.add_argument('--checker',type=Path,required=True)
p.add_argument('--existing-export',type=Path)
p.add_argument('--output',type=Path,default=ROOT/'verification/recheck')
a=p.parse_args();a.output.mkdir(parents=True,exist_ok=True)
roots=[r['name'] for r in csv.DictReader((ROOT/'verification/PUBLIC_THEOREM_DECLARATIONS.csv').open())]
assert len(roots)==286
export=a.output/'choosing-two.ndjson';commands=[]
if a.existing_export:
    source=a.existing_export.resolve()
    if source.suffix=='.gz':
        with gzip.open(source,'rb') as src,export.open('wb') as dst:shutil.copyfileobj(src,dst)
    else:shutil.copyfile(source,export)
else:
    assert a.exporter,'Specify --exporter or --existing-export'
    cmd=['lake','env',str(a.exporter.resolve()),'PriceOfChoosingTwo','--',*roots]
    commands.append(cmd)
    with export.open('wb') as f:subprocess.run(cmd,cwd=ROOT/'lean',stdout=f,check=True)
config=dict(export_file_path=str(export.resolve()),num_threads=2,stack_size_bytes=67108864,
            permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,
            nat_extension=True,string_extension=True,print_axioms=True,pp_to_stdout=True,
            print_success_message=True,pp_declars=roots)
config_path=a.output/'nanoda-config.json';config_path.write_text(json.dumps(config,indent=2)+'\n')
cmd=[str(a.checker.resolve()),str(config_path.resolve())];commands.append(cmd);start=time.monotonic()
with (a.output/'nanoda.log').open('wb') as f:result=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
log=(a.output/'nanoda.log').read_text(encoding='utf-8')
status='PASS' if result.returncode==0 and 'with no errors' in log else 'FAIL'
receipt=dict(status=status,exit_code=result.returncode,elapsed_seconds=time.monotonic()-start,
             export_sha256=hashlib.sha256(export.read_bytes()).hexdigest(),roots_requested=len(roots),
             command_template='nanoda_bin CONFIG.json; optional lake env EXPORTER PriceOfChoosingTwo -- INDEXED_ROOTS',axioms=config['permitted_axioms'],nat_extension=True,string_extension=True)
(a.output/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt,indent=2));assert status=='PASS',log[-3000:]
