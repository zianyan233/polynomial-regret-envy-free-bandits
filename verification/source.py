"""Optional provenance check. Pass the original NeurIPS proceedings PDF."""
import hashlib
from pathlib import Path
import sys

import pymupdf


def digest(data):
    return hashlib.sha256(data).hexdigest()


pdf = Path(sys.argv[1])
target = (Path(__file__).resolve().parents[1] / 'TARGET.md').read_text(encoding='utf-8')
quote, = [line[2:] for line in target.splitlines() if line.startswith('> ')]
if digest(pdf.read_bytes()) not in target:
    raise ValueError("PDF hash mismatch")
with pymupdf.open(pdf) as doc:
    text = ' '.join(doc[9].get_text().split())
start = text.index(quote)
sentence = text[start:text.index('.', start)+1]
if digest(sentence.encode()) not in target:
    raise ValueError("Question hash mismatch")
print("Matched the proceedings PDF, quoted clause and full sentence on page 10")
print(sentence)
