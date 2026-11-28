"""Verify a release archive's extracted files using its SHA-256 inventory."""
from pathlib import Path,PurePosixPath
import argparse,hashlib,json
p=argparse.ArgumentParser();p.add_argument('--root',type=Path,default=Path(__file__).resolve().parents[1]);a=p.parse_args();root=a.root.resolve()
listed=[];errors=[]
for line in (root/'SHA256SUMS.txt').read_text(encoding='utf-8').splitlines():
 digest,name=line.split('  ',1);rel=PurePosixPath(name)
 if rel.is_absolute() or '..' in rel.parts:errors.append('Unsafe path: '+name);continue
 f=root/Path(*rel.parts)
 if not f.is_file():errors.append('Missing: '+name);continue
 h=hashlib.sha256()
 with f.open('rb') as stream:
  for block in iter(lambda:stream.read(1024*1024),b''):h.update(block)
 if h.hexdigest()!=digest:errors.append('Hash mismatch: '+name)
 listed.append(name)
actual={f.relative_to(root).as_posix() for f in root.rglob('*') if f.is_file() and '.git' not in f.relative_to(root).parts}
extra=actual-set(listed)-{'SHA256SUMS.txt'}
if extra:errors.append('Unlisted files: '+repr(sorted(extra)))
print(json.dumps(dict(status='PASS' if not errors else 'FAIL',checked_files=len(listed),total_files=len(actual),errors=errors),indent=2))
raise SystemExit(bool(errors))
