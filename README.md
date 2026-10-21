# The Hilton–Milner theorem in Lean 4

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A family `𝒜` of `k`-subsets of `Fin n` is *intersecting* if any two members meet
(Mathlib's `Set.Intersecting`), and *nontrivial* if no element lies in all of its members. All
statements are in the namespace `HiltonMilnerTheorem`:

1. `hilton_milner`, **the Hilton–Milner theorem (1967).** If `k ≥ 2` and `n > 2k`, every
   nontrivial intersecting family of `k`-subsets of an `n`-set has at most
   `C(n − 1, k − 1) − C(n − k − 1, k − 1) + 1` members.
2. `exists_hiltonMilner_family`: the bound is attained.

By the Erdős–Ko–Rado theorem (`Finset.erdos_ko_rado` in Mathlib) every intersecting family has at
most `C(n − 1, k − 1)` members; Hilton–Milner is the bound for families not contained in a star.
Mathlib does not contain the Hilton–Milner theorem.

## Files

- [`Challenge.lean`](Challenge.lean): the audited statements. It imports only Mathlib.
- [`Solution.lean`](Solution.lean) and [`HiltonMilnerLib/`](HiltonMilnerLib): the proofs.
- [`comparator.json`](comparator.json): the theorems that are compared.
- [`MATHLIB_DEFINITIONS.md`](MATHLIB_DEFINITIONS.md): verbatim copies of the Mathlib definitions
  used.
- [`formalization.yaml`](formalization.yaml): provenance, sources and process.

## How the proofs go

* **Shifting** (`Shift.lean`). The shift `z → y` (Mathlib's UV-compression with `u = {y}`,
  `v = {z}`) preserves the size of a family, uniformity and the cross-intersecting property, and
  strictly decreases the weight `∑_A ∑_{x ∈ A} x` when `y < z` and it changes the family.
* **Cross-intersecting families** (`CrossIntersecting.lean`). If `𝒜, ℬ` are nonempty families of
  `a`-subsets of an `m`-set, `m ≥ 2a ≥ 2`, and every member of `𝒜` meets every member of `ℬ`, then
  `|𝒜| + |ℬ| ≤ C(m, a) − C(m − a, a) + 1`. The case `m = 2a` uses complements; for `m > 2a`, both
  families are shifted into the top element `z` and split into the members avoiding `z` and those
  through `z`, and induction on `m` applies.
* **Hilton–Milner** (`HMCore.lean`), by induction on `n` and on the weight. If a shift into the top
  element `z` would make the family trivial, every member meets the shifted pair `{y, z}`, and the
  members through exactly one of `y, z` form two nonempty cross-intersecting families of
  `(k − 1)`-sets on `n − 2` points. Otherwise the family is fixed by all shifts into `z`; the
  members avoiding `z` form a nontrivial intersecting family on `n − 1` points (induction), and the
  members through `z`, with `z` removed, form an intersecting family of `(k − 1)`-sets that either
  is nontrivial (induction) or lies in a star and meets a fixed `k`-set.
* **Extremal family** (`HiltonMilner.lean`): the sets containing `0` and meeting
  `B = {1, …, k}`, together with `B`.

## Sources

* A. J. W. Hilton, E. C. Milner, *Some intersection theorems for systems of finite sets*, Quart. J.
  Math. Oxford 18 (1967) 369–384, doi:10.1093/qmath/18.1.369.
* P. Frankl, Z. Füredi, *Non-trivial intersecting families*, J. Combin. Theory Ser. A 41 (1986)
  150–153, doi:10.1016/0097-3165(86)90121-4.

## Authorship and use of AI

The author chose the result. The statements were checked by exhaustive search on small cases
(`(n, k) = (5, 2), (6, 2), (7, 2), (7, 3)`). Harmonic's Aristotle was unavailable at the time, so
the Lean proof was written with Claude in Claude Code and checked locally. Lean checks everything
mechanically. See `formalization.yaml`.

## Building

Lean `v4.35.0-rc3`, Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`:

```bash
lake exe cache get
lake build
```
