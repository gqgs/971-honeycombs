# 971 hyperbolic honeycombs

This manuscript gives a Lean-verified census for a specified square/hexagon-faced family at one edge length. The 2,237 original settings and 8,209 tagged presentations give the same 971 classes, both up to ambient isometry and up to orientation-preserving isometry. This is not an unrestricted census.

- [Manuscript](paper/manuscript.pdf) and [editable LaTeX](paper/manuscript.tex)
- [Searchable class index](data/class-keys-971.html): download the HTML file from GitHub and open it in your browser. A [CSV version](data/class-keys-971.csv) is also available.
- [Lean source and independent replay](proof/README.md)
- [Citation metadata](CITATION.cff) and [licenses](LICENSE.md)

## Two views of the same tiling

| Outside the Klein ball | Inside the honeycomb |
|:---:|:---:|
| ![A wireframe ball showing an E08 cube and hexagonal-prism patch in the Klein model](paper/projections/klein-exterior.webp) | ![Interior view showing adjoining teal and violet cells with amber edges](paper/projections/klein-interior.webp) |

The left image shows a finite patch of the E08 cube-and-prism tiling in the Klein ball. The right image moves the viewpoint inside that same tiling. Both views are **before** wall erasure; [the worked example](paper/manuscript.pdf) shows how erasing two shared square faces joins a cube to two prisms.

## Reproduction

Build the paper from `paper/` with `latexmk -pdf manuscript.tex`. To check this package and the 971-key index, run `python3 -B tools/check-package.py`. That check does not replay the Lean proof. To rebuild the bounded proof from source, see the [independent replay guide](proof/README.md), then run from the repository root:

```sh
bash proof/replay.sh /absolute/path/to/new-build
```

The [earlier fixed-metric census](https://github.com/gqgs/hyperbolic-honeycomb-census) concerns a different cell inventory and metric.
