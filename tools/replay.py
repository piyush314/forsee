"""Run all code cells in order without opening sockets. Run only on trusted notebooks."""
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError('Disable Python optimization to enable the notebook assertions.')
path=Path(__file__).resolve().parents[1]/'MatrixLab.ipynb'
book=json.loads(path.read_text())
scope={'__name__':'__main__'}
count=0
for cell in book['cells']:
    if cell['cell_type']!='code':
        continue
    count+=1
    source=''.join(cell['source'])
    exec(compile(source, f'{path.name} cell {count}', 'exec'), scope)
print('All assertions passed in',count,'code cells.')
