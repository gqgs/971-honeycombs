# 971 hyperbolic honeycombs

This manuscript gives a Lean-verified census for a specified square/hexagon-faced family at one edge length. The 2,237 original settings and 8,209 tagged presentations give the same 971 classes, both up to ambient isometry and up to orientation-preserving isometry. This is not an unrestricted census.

- [Manuscript](paper/manuscript.pdf) and [editable LaTeX](paper/manuscript.tex)
- [Searchable class index](data/class-keys-971.html) and [CSV](data/class-keys-971.csv)
- [Lean entry points and reproducibility status](proof/README.md)
- [Citation metadata](CITATION.cff) and [proposed licenses](LICENSE.md)

Build the paper from `paper/` with `latexmk -pdf manuscript.tex`. To check this package and the 971-key index, run `python3 -B tools/check-package.py`. That check does not replay the Lean proof.

The [earlier fixed-metric census](https://github.com/gqgs/hyperbolic-honeycomb-census) concerns a different cell inventory and metric.
