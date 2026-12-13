from pathlib import Path
from hashlib import sha256
from collections import Counter
import csv, json
root = Path(__file__).resolve().parents[1]
m = json.loads((root / "SHA256SUMS.json").read_text())
for k, digest in m.items():
    assert sha256((root / k).read_bytes()).hexdigest() == digest, k
with (root / "data/class-keys-971.csv").open(newline="") as f:
    rows = list(csv.DictReader(f))
assert len(rows) == len({(r["Namespace"], r["Index"]) for r in rows}) == len({r["Exact Lean code"] for r in rows}) == 971
counts = Counter(r["Namespace"] for r in rows)
assert sorted(counts.values()) == [11, 132, 828], counts
print("971 distinct class keys:", dict(counts))
print("Package checks passed; the Lean proof was not replayed.")
