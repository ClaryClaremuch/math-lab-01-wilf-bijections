# Scope and related work

## Claim

At every length, A = Av(2143, 246135) and B = Av(2413) have equal joint counts at each pair of inverse descent and inverse left-to-right minimum position sets and each active-site count. Intersecting both classes with Av(3142) gives a second equality at each such pair of sets and each skew-component count. These are the two rows of Theorem 1.

Matching in insertion order at fixed statistics yields the two specified bijections. The second one extends the restricted matching to the complement separately for each pair of position sets. No equality between the two bijections is asserted. The construction enumerates the full permutation list at a given length. It makes no efficiency claim.

## Earlier results

[Burstein and Pantone, Theorem 2.2 and Section 3](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2015/0006/0001/JOC-2015-0006-0001-a004.pdf#page=11) proved the restricted count, stated the full count as Conjecture 3.1 and asked for a bijection preserving 3142-avoidance. The [author's publication page](https://www.jaypantone.com/publications/004-unbalanced-we/) also gives the conjecture. [Burstein's 2014 slides](https://www.academia.edu/111059308/Unbalanced_Wilf_equivalences) discuss descent and record refinements in the inverse formulation.

[OEIS A022558](https://oeis.org/A022558) gives an inverse formulation of the counting problem. An earlier [Open Math Agents submission](https://github.com/lefttosolve2/open-math-agents/pull/310460) opened on 17 December 2026 UTC. The [source version inspected](https://github.com/lefttosolve2/open-math-agents/blob/a724ae72bb445a9e0ae7c634f0fa31200864fe4e/proofs/oeis-a022558.lean) at commit `a724ae72bb445a9e0ae7c634f0fa31200864fe4e` has SHA-256 `8d20a930f27c7f9021c07dc446b24e2473750257843264882a109567b15d75e1`. Its conclusion compares counts for Av(2143, 415263) and Av(1342) using a common recurrence. Inversion takes the former class to A. [Stankova's equivalence](https://doi.org/10.1016/0012-365X(94)90242-9) identifies the counts for 4132 and 3142. Inverting 4132 and reversing the result gives 1342. Inverting 3142 gives 2413. Hence the full counts in that submission correspond to the ones here. The external file was read for scope and its Lean build was not reproduced in this project.

Combining the unrefined counts would already give a bijection respecting the extra avoidance condition by arbitrary matching on the subclasses and their complements. This paper proves the joint refinements directly using insertion histories. The formal proof is independent of both earlier counting arguments.

Related single-pattern refinements appear in [Bloom](https://arxiv.org/abs/1305.6616) and [Zhou, Zang and Yan](https://doi.org/10.1016/j.jcta.2024.105863). For the latter we used the public description of the results. We searched for the original title, conjecture, OEIS entry, pattern symmetries including 246135, 415263, 362514 and 531642, Egge triples and descent and record refinements. The material reviewed did not yield an earlier statement of the exact two joint identities here. The search was limited to accessible material. We make no claim of priority.

## Review boundaries

Internal checks compared the split obstructions, the retained pure prefix and the lower gaps with the formal state relation. A separate review compared the last-reset and distinguished-move decompositions, degree induction and terminal tests with the path equations. The two count equalities and the mapped statistic laws are stated in [the checked Lean source](Wilf.lean). [Verification.md](Verification.md) gives the exact declaration names, axiom reports and reproduction commands.

The mathematical development, prose, code and internal review were carried out by OpenAI Codex research agents. No external peer review is claimed. Lean checks the formal declarations. The translation between the mathematical terminology and definitions, the accuracy of the bibliography and the independent Python implementation remain matters for reader inspection.
