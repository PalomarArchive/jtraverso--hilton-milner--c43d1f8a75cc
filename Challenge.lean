/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The Hilton–Milner theorem

A family `𝒜` of `k`-subsets of `Fin n` is *intersecting* if any two of its members meet
(`Set.Intersecting`), and *nontrivial* if no element lies in all of its members.

* `HiltonMilnerTheorem.hilton_milner`: **Hilton–Milner (1967).** If `k ≥ 2` and `n > 2k`, every
  nontrivial intersecting family of `k`-subsets of an `n`-set has at most
  `C(n − 1, k − 1) − C(n − k − 1, k − 1) + 1` members.
* `HiltonMilnerTheorem.exists_hiltonMilner_family`: the bound is attained.

By the Erdős–Ko–Rado theorem (`Finset.erdos_ko_rado` in Mathlib) every intersecting family has at
most `C(n − 1, k − 1)` members, with equality only for stars; the Hilton–Milner theorem is the
corresponding bound for families that are not contained in a star.

The Mathlib definitions used in these statements are reproduced verbatim, with file and line at the
pinned Mathlib revision, in `MATHLIB_DEFINITIONS.md` at the root of this repository.
-/

@[expose] public section

open Finset

namespace HiltonMilnerTheorem

/-- **Hilton–Milner (1967).** -/
theorem hilton_milner {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < n) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting) (hs : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hnt : ∀ x : Fin n, ∃ A ∈ 𝒜, x ∉ A) :
    #𝒜 ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  sorry

/-- The Hilton–Milner bound is attained. -/
theorem exists_hiltonMilner_family {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < n) :
    ∃ 𝒜 : Finset (Finset (Fin n)), (𝒜 : Set (Finset (Fin n))).Intersecting ∧
      (𝒜 : Set (Finset (Fin n))).Sized k ∧ (∀ x : Fin n, ∃ A ∈ 𝒜, x ∉ A) ∧
      #𝒜 = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  sorry

end HiltonMilnerTheorem
