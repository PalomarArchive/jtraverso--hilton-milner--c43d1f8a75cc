/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import HiltonMilnerLib.HiltonMilner

/-!
# Proofs of the statements in `Challenge.lean`

The theorems are proved in `HiltonMilnerLib/` (namespace `HiltonMilner`) for families of finite
sets of naturals over a ground set `X`, and transported to `Fin n`. `Shift.lean` uses Mathlib's
UV-compressions as shifts `z → y`, which preserve size, uniformity and the cross-intersecting
property and decrease a weight. `CrossIntersecting.lean` proves that nonempty cross-intersecting
families of `a`-sets of an `m`-set (`m ≥ 2a`) have at most `C(m, a) − C(m − a, a) + 1` members in
total. `HMCore.lean` proves the bound by induction on `n` and on the weight: if a shift into the
top element makes the family trivial, all members meet a pair and the cross-intersecting bound
applies; otherwise the family splits at the top element and induction applies.
-/

@[expose] public section

open Finset

namespace HiltonMilnerTheorem

/-- **Hilton–Milner (1967).** -/
theorem hilton_milner {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < n) {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Intersecting) (hs : (𝒜 : Set (Finset (Fin n))).Sized k)
    (hnt : ∀ x : Fin n, ∃ A ∈ 𝒜, x ∉ A) :
    #𝒜 ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 :=
  HiltonMilner.hilton_milner hk hkn h𝒜 hs hnt

/-- The Hilton–Milner bound is attained. -/
theorem exists_hiltonMilner_family {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k < n) :
    ∃ 𝒜 : Finset (Finset (Fin n)), (𝒜 : Set (Finset (Fin n))).Intersecting ∧
      (𝒜 : Set (Finset (Fin n))).Sized k ∧ (∀ x : Fin n, ∃ A ∈ 𝒜, x ∉ A) ∧
      #𝒜 = (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 :=
  HiltonMilner.exists_hiltonMilner_family hk hkn

end HiltonMilnerTheorem
