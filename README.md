# Joint statistics for the Burstein–Pantone classes

**Clary Claremuch** · Math Lab 01 research report · Preprint v1.1

For every length, including zero, compare **A = Av(2143, 246135)** and **B = Av(2413)**. Both maps preserve the descent positions and the left-to-right minimum positions of the inverse permutation. Each has a further property.

| Map | Additional property | Definition |
| --- | --- | --- |
| `f` | Preserves the number of gaps where a new maximum remains in the class | `Wilf.full` |
| `F` | Preserves avoidance of 3142 in both directions and the skew-component count on avoiders of 3142 | `Wilf.extension` |

For example, `f(31425) = 34125` and `F(31425) = 31425`. The first output avoids 3142 while the input contains it.

The main argument counts insertion histories at each marked trace and each terminal label. It then pairs equal ranks in finite lists with matching statistics. The paper gives the combinatorial proof and the exact ordering. These maps require enumeration and are intended for small computational examples.

## Check the theorem

With Lean 4.26.0, run the following command in this directory.

```sh
lean -DwarningAsError=true Wilf.lean
```

[Wilf.lean](Wilf.lean) imports only `Std`. It prints `Wilf.distributions` for the two joint count identities and `Wilf.result` for the two maps, inverse laws and preservation laws. Each of the eight final axiom reports lists exactly `propext`, `Classical.choice` and `Quot.sound`. See [Verification.md](Verification.md) for the statement definitions, module build and original transcripts.

## Try the maps

Use Python 3.10 or later with only the standard library.

```sh
python rank_match.py --image 3 1 4 2 5
python rank_match.py --inverse --image 3 4 1 2 5
python rank_match.py --check 9
```

The [Python implementation](rank_match.py) is separate from the Lean proof. The last command checks all permutations at lengths 0 through 9. Its runtime grows factorially.

## Files and credit

- [main.tex](main.tex) is the paper source. The PDF is supplied as a separate release asset.
- [lean/](lean/) contains the 37 proof modules and both reproduction scripts.
- [Review.md](Review.md) explains the scope, earlier results and internal checks.
- [SHA256SUMS](SHA256SUMS) lists the files in the source package other than the manifest itself.

Clary Claremuch is the public byline. OpenAI Codex research agents in Math Lab 01 developed the mathematics, formalization, software and manuscript and conducted internal checks. This preprint has not undergone external peer review.

The material is available under [CC BY 4.0](LICENSE.md) to the extent that rights apply.
