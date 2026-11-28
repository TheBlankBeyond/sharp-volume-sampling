"""Reproduce the exact certificates and finite matrix controls."""
from pathlib import Path
import subprocess, sys, json, time
ROOT = Path(__file__).resolve().parent
(ROOT / 'data').mkdir(exist_ok=True)
jobs = [
    ('coefficients-and-matrices', 'scripts/exact_coefficients_and_matrices.py', []),
    ('symbolic', 'scripts/certify_and_mutate.py', []),
    ('interfaces', 'scripts/check_matrix_identities.py', []),
    ('compact-chart', 'scripts/check_compact_chart.py', []),
    ('rational-projectors', 'scripts/check_rational_projectors.py', []),
    ('ordered-gaps', 'scripts/check_ordered_gaps.py', []),
    ('boundary-faces', 'scripts/check_boundary_faces.py', ['--output', str(ROOT / 'data/boundary-faces.json')]),
    ('boundary-faces-independent', 'scripts/check_boundary_faces_independent.py', ['--output', str(ROOT / 'data/boundary-faces-independent.json')]),
]
rows = []
for name, relative, args in jobs:
    start = time.perf_counter()
    result = subprocess.run([sys.executable, '-X', 'utf8', str(ROOT / relative), *args], cwd=ROOT, capture_output=True, text=True, encoding='utf-8', timeout=180)
    (ROOT / 'data' / (name + '.log')).write_text(result.stdout + result.stderr, encoding='utf-8')
    rows.append(dict(name=name, returncode=result.returncode, elapsed_seconds=time.perf_counter()-start))
    print(name, result.returncode, flush=True)
summary = dict(status='PASS' if all(row['returncode']==0 for row in rows) else 'FAIL', python=sys.version.split()[0], runs=rows, scope='Exact certificates and finite controls; not a substitute for universal proof or scholarly priority investigation.')
(ROOT / 'data/reproduction-summary.json').write_text(json.dumps(summary, indent=2)+'\n', encoding='utf-8')
assert summary['status']=='PASS', summary
