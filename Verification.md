# Verification for v1.1

## Standalone proof

Use Lean **4.26.0** (release commit `d8204c9fd894f91bbb2cdfec5912ec8196fd8562`). [lean-toolchain](lean-toolchain) pins this version. The proof imports only `Std` from that distribution. It needs no Mathlib checkout, generated data, project object file or network access once the toolchain is installed.

```sh
lean --version
lean -DwarningAsError=true Wilf.lean
```

The command should exit with status zero, display `Wilf.distributions` and `Wilf.result` and print the eight axiom reports in [evidence/lean-standalone.txt](evidence/lean-standalone.txt). A second run with `lean --trust=0 -DwarningAsError=true Wilf.lean` produced the same output. Both runs use the same Lean implementation.

## What the declarations establish

The following declarations quantify over **every natural length**. Each has the axiom set `propext`, `Classical.choice` and `Quot.sound`. The proof adds no axioms and contains no proof placeholders.

| Declaration in `Wilf` | Scope |
| --- | --- |
| `distributions` | The two joint count equalities of Theorem 1, for arbitrary lists of positions and a prescribed count |
| `result` | Both inverse laws and all statistic laws of the named maps `full` and `extension` |
| `treeRefinement` | A bijection preserving the active count and both inverse position lists |
| `restrictedForestBijection` | A bijection on the 3142-avoiding subclasses preserving the skew-component count |
| `avoidanceExtension` | A full bijection that respects 3142-avoidance and agrees with the restricted bijection on its domain |
| `preservingBijection` | The basic 3142-preservation question, with both inverse laws |
| `baseline` | The conjunction of the active-count, restricted and extension existence statements |
| `jointExtension` | A single bijection preserving both inverse position lists and 3142-avoidance, plus the skew count on avoiders |

Two names retain terminology from earlier work. Their propositions are existence statements with specified laws. All witnesses here use **insertion-order ranks**. The full and extension maps are different. The theorem does not assert that a single map preserves both the active-site count and 3142-avoidance.

## Reading the definitions

1. In [PatternAvoidance.lean](lean/PatternAvoidance.lean), a permutation consists of inverse functions on `Fin n` with both equations. `Contains` quantifies over strictly increasing positions in range and compares each pair of values with the corresponding pattern entries. `A` excludes 2143 and 246135, and `B` excludes 2413. The order of labels in a pattern matters. The labels themselves need no index shift.
2. In [FormalTarget.lean](lean/FormalTarget.lean), `inverseDescents` and `inverseLeftToRightMinima` list positions in increasing order, starting at zero. Add one for the paper's convention. `ActiveA` and `ActiveB` count legal insertions at all gaps from 0 through n. `skewComponentCount` is zero at size zero and otherwise one plus the number of proper skew cuts.
3. [Words.lean](lean/Words.lean) connects class membership after insertion to the gap tests. [Simulation.lean](lean/Simulation.lean) proves the ordered correspondence to state moves. The segment recurrences in [Segments.lean](lean/Segments.lean) instantiate the simultaneous induction in [Agreement.lean](lean/Agreement.lean). `History.Geo.actual_equal` transfers the resulting identity to physical insertions.
4. In [Counts.lean](lean/Counts.lean), `perms` enumerates parents in order and their gap choices from left to right. `level_equal` compares trace fibres after any common test on the terminal statistic. [Enumeration.lean](lean/Enumeration.lean) proves completeness and absence of duplicates and defines `byRank`. [Statistics.lean](lean/Statistics.lean) identifies the terminal labels with the active count minus one or the skew count.
5. [Distributions.lean](lean/Distributions.lean) proves `trail_iff`, the equivalence of trace equality and equality of both position lists. `slice` applies the requested position and class tests to the full ordered enumeration. If no permutation realizes a specified pair of lists, both slices are empty. This also handles unsorted or repeated positions.
6. [Bijections.lean](lean/Bijections.lean) proves the matching list lengths and defines the maps using finite indices. For the second map, `some k` marks avoiders with k components and `none` marks all other permutations. For each trace, subtracting the restricted count from the full count gives equality for `none`. [Result.lean](lean/Result.lean) states the laws of both named inverse pairs in the original permutation statistics.

## Rebuild the modules

From the archive root, with Python 3.10 or later and the pinned Lean on the executable search path, run

```sh
python -I -B -X utf8 lean/verify.py
python -I -B -X utf8 lean/standalone.py Rebuilt.lean
python -I -B -c "from pathlib import Path as P; assert P('Rebuilt.lean').read_bytes() == P('Wilf.lean').read_bytes()"
```

The first command also accepts `--lean` followed by the full path to the Lean executable. It checks the version, builds the 37 source modules in dependency order in a fresh temporary directory with an isolated `LEAN_PATH`, treats warnings as errors and checks the eight final axiom reports. [The modular transcript](evidence/lean-modules.txt) records each module's SHA-256 digest. The standalone assembly omits local imports and diagnostic commands, wraps each module body in a section, and supplies the final checks once.

## Independent computation

```sh
python -I -B rank_match.py --check 9
python -I -B rank_match.py --image 3 1 4 2 5
```

The first command constructs the two tables and checks both directions over an independent traversal of all permutations at each length. It tests inverse positions directly and checks the extra avoidance condition and the skew count where required. Full keys use the number of positive legal gaps, which fixes the total count because gap zero is always legal. In the second command the trace is `FURUU`, with `F, R, D, U` denoting the paper's first letter, later front insertion, ordinary left move and ordinary right move, respectively. The outputs are 34125 and 31425.

See [evidence/rank-check.txt](evidence/rank-check.txt) for the complete count table. The Lean definitions use classical decisions and are noncomputable. The Python program implements the rank recipe separately. No theorem about the Python source or its execution is asserted.

## Files and typesetting

The archive manifest records SHA-256 over the file bytes. With a compatible utility use `sha256sum -c SHA256SUMS` at the archive root. The separate release digest list covers the PDF, ZIP, standalone proof and release text.

Build [main.tex](main.tex) with `tectonic --untrusted main.tex` or a suitable LaTeX distribution. The supplied PDF used Tectonic 0.17.0+20260731 with cached resources and `SOURCE_DATE_EPOCH=1797724800`. Other engines, fonts and resource bundles may produce different PDF bytes.
