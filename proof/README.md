# Reproduce the bounded Lean census

The executable entry point is `kernel/TwinHistoricalCensus.lean`. It imports the census in `kernel/TwinPreviousCensus.lean`. In `SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Joined`, `census_2237` and `census_8209` give the two bounded quotient counts and `correspondence` describes the relation to one class key per equivalence class. The historical exact-cover conclusion is in the parent `Twins` namespace.

## Independent source replay

Use x86-64 Linux, Lean 4.24.0 and Lake (the root toolchain file is suitable for elan), Python 3.11 or later, Bash, and several GB of disk for the pinned upstream packages and proof objects. The widest historical geometric modules are memory-intensive. The replay compiles project modules serially. It does not read an existing project build or import any project proof object that it did not compile itself.

From the repository root:

```bash
bash proof/replay.sh /path/to/new-build
```

The script fetches the pinned upstream packages and their public mathlib cache, verifies the checked-out upstream commit IDs, and compiles every project module in the reachable source graph from an empty output directory. The mathlib cache is upstream-only; no historical project cache is required. It checks the historical object hashes for the final 73-module checkpoint and the explicitly pinned imports, and compares all 116 named axiom reports with the recorded result. Review the generated `replay-receipt.json` on success.

`kernel/sources.json` lists the exact project sources used. The supplied sources include the generated literal Lean tables. Rebuilding these tables from an endpoint-worker enumeration is a separate provenance check, not required to check the Lean theorem against the supplied tables. The two older Python excerpts here document the historical route; they are not the standalone build entry point.

The [historical kernel receipt](historical-kernel.json) records the checkpoint against which the replay compares. The certified result is restricted to the populations stated in the manuscript, not the unrestricted census.

