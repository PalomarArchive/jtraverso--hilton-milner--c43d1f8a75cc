/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import HiltonMilnerLib.Shift

/-!
# Nonempty cross-intersecting families

`HiltonMilner.cross_bound`: if `𝒜, ℬ` are nonempty families of `a`-subsets of an `m`-set with
`m ≥ 2a ≥ 2`, and every member of `𝒜` meets every member of `ℬ`, then
`|𝒜| + |ℬ| ≤ C(m, a) − C(m − a, a) + 1` (Hilton–Milner). The proof shifts both families into the
top element and splits on it.
-/

@[expose] public section

open Finset

namespace HiltonMilner

/-- The number of `r`-subsets of `Y` meeting `B ⊆ Y`. -/
lemma card_meeting {Y B : Finset ℕ} (hBY : B ⊆ Y) (r : ℕ) :
    #((powersetCard r Y).filter (fun D => (D ∩ B).Nonempty)) =
      (#Y).choose r - (#Y - #B).choose r := by
  have h1 := card_filter_add_card_filter_not (s := powersetCard r Y)
    (fun D => (D ∩ B).Nonempty)
  have h2 : (powersetCard r Y).filter (fun D => ¬ (D ∩ B).Nonempty) = powersetCard r (Y \ B) := by
    ext D
    simp only [mem_filter, mem_powersetCard, not_nonempty_iff_eq_empty, subset_sdiff]
    constructor
    · rintro ⟨⟨hDY, hD⟩, hDB⟩
      exact ⟨⟨hDY, disjoint_iff_inter_eq_empty.2 hDB⟩, hD⟩
    · rintro ⟨⟨hDY, hdis⟩, hD⟩
      exact ⟨⟨hDY, hD⟩, disjoint_iff_inter_eq_empty.1 hdis⟩
  rw [h2, card_powersetCard, card_sdiff_of_subset hBY, card_powersetCard] at h1
  omega

/-- The members avoiding `z`. -/
abbrev low (z : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) := 𝒜.filter (fun A => z ∉ A)

/-- The members through `z`, with `z` removed. -/
abbrev high (z : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (𝒜.filter (fun A => z ∈ A)).image (fun A => A.erase z)

lemma card_low_add_high (z : ℕ) (𝒜 : Finset (Finset ℕ)) :
    #𝒜 = #(low z 𝒜) + #(high z 𝒜) := by
  rw [card_image_of_injOn]
  · have := card_filter_add_card_filter_not (s := 𝒜) (fun A => z ∈ A)
    rw [show low z 𝒜 = 𝒜.filter (fun A => ¬ z ∈ A) from rfl]
    omega
  · intro A hA B hB hAB
    simp only [coe_filter, Set.mem_ofPred_eq] at hA hB
    rw [← insert_erase hA.2, ← insert_erase hB.2]
    exact congrArg (insert z) hAB

lemma mem_high {z : ℕ} {𝒜 : Finset (Finset ℕ)} {C : Finset ℕ} :
    C ∈ high z 𝒜 ↔ ∃ A ∈ 𝒜, z ∈ A ∧ A.erase z = C := by
  simp only [mem_image, mem_filter, and_assoc]

lemma low_subset {a z : ℕ} {X : Finset ℕ} {𝒜 : Finset (Finset ℕ)} (h𝒜 : 𝒜 ⊆ powersetCard a X) :
    low z 𝒜 ⊆ powersetCard a (X.erase z) := by
  intro A hA
  rw [mem_filter] at hA
  have hA' := mem_powersetCard.1 (h𝒜 hA.1)
  refine mem_powersetCard.2 ⟨fun x hx => mem_erase.2 ⟨?_, hA'.1 hx⟩, hA'.2⟩
  rintro rfl; exact hA.2 hx

lemma high_subset {a z : ℕ} {X : Finset ℕ} {𝒜 : Finset (Finset ℕ)}
    (h𝒜 : 𝒜 ⊆ powersetCard a X) : high z 𝒜 ⊆ powersetCard (a - 1) (X.erase z) := by
  intro C hC
  obtain ⟨A, hA, hzA, rfl⟩ := mem_high.1 hC
  have hA' := mem_powersetCard.1 (h𝒜 hA)
  exact mem_powersetCard.2 ⟨erase_subset_erase _ hA'.1, by rw [card_erase_of_mem hzA, hA'.2]⟩

/-- A member through `z` meets a member avoiding `z` outside `z`. -/
lemma cross_high_low {z : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ) :
    Cross (high z 𝒜) (low z ℬ) := by
  intro C hC B hB
  obtain ⟨A, hA, hzA, rfl⟩ := mem_high.1 hC
  rw [mem_filter] at hB
  obtain ⟨w, hw⟩ := h A hA B hB.1
  rw [mem_inter] at hw
  refine ⟨w, mem_inter.2 ⟨mem_erase.2 ⟨?_, hw.1⟩, hw.2⟩⟩
  rintro rfl; exact hB.2 hw.2

lemma card_union_lt_of_mem {A B X : Finset ℕ} {a z : ℕ} (hA : #A = a) (hB : #B = a)
    (hzA : z ∈ A) (hzB : z ∈ B) (hX : 2 * a ≤ #X) : #(A ∪ B) < #X := by
  have h1 := card_union_add_card_inter A B
  have h2 : 0 < #(A ∩ B) := card_pos.2 ⟨z, mem_inter.2 ⟨hzA, hzB⟩⟩
  omega

/-- Shifts into the top element of the ground set decrease the weight. -/
lemma lt_max_of_mem_erase {X : Finset ℕ} (hX : X.Nonempty) {y : ℕ} (hy : y ∈ X.erase (X.max' hX)) :
    y < X.max' hX :=
  lt_of_le_of_ne (X.le_max' y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)

lemma fwt_sh_le {y z : ℕ} (hyz : y < z) (𝒜 : Finset (Finset ℕ)) : fwt (sh y z 𝒜) ≤ fwt 𝒜 := by
  by_cases h : sh y z 𝒜 = 𝒜
  · rw [h]
  · exact (fwt_sh_lt hyz h).le

lemma sh_nonempty {y z : ℕ} {𝒜 : Finset (Finset ℕ)} (h : 𝒜.Nonempty) : (sh y z 𝒜).Nonempty := by
  rw [← card_pos, card_sh]; exact card_pos.2 h

/-- The base case `m = 2a`. -/
lemma cross_bound_base {X : Finset ℕ} {a : ℕ} (hX : #X = 2 * a) {𝒜 ℬ : Finset (Finset ℕ)}
    (h𝒜 : 𝒜 ⊆ powersetCard a X) (hℬ : ℬ ⊆ powersetCard a X) (hc : Cross 𝒜 ℬ) :
    #𝒜 + #ℬ ≤ (2 * a).choose a := by
  have himg : 𝒜.image (fun A => X \ A) ⊆ powersetCard a X \ ℬ := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    have hA' := mem_powersetCard.1 (h𝒜 hA)
    refine mem_sdiff.2 ⟨mem_powersetCard.2 ⟨sdiff_subset, ?_⟩, fun hB => ?_⟩
    · rw [card_sdiff_of_subset hA'.1, hX, hA'.2]; omega
    · obtain ⟨w, hw⟩ := hc A hA _ hB
      rw [mem_inter, mem_sdiff] at hw
      exact hw.2.2 hw.1
  have hinj : Set.InjOn (fun A => X \ A) 𝒜 := by
    intro A hA B hB hAB
    have hA' := (mem_powersetCard.1 (h𝒜 hA)).1
    have hB' := (mem_powersetCard.1 (h𝒜 hB)).1
    simp only at hAB
    rw [← Finset.sdiff_sdiff_eq_self hA', ← Finset.sdiff_sdiff_eq_self hB', hAB]
  have := card_le_card himg
  rw [card_image_of_injOn hinj, card_sdiff_of_subset hℬ, card_powersetCard, hX] at this
  have : #ℬ ≤ (2 * a).choose a := by
    have := card_le_card hℬ; rwa [card_powersetCard, hX] at this
  omega

/-- **Nonempty cross-intersecting families (Hilton–Milner).** -/
theorem cross_bound (m : ℕ) : ∀ (X : Finset ℕ), #X = m → ∀ a, 1 ≤ a → 2 * a ≤ m →
    ∀ 𝒜 ℬ : Finset (Finset ℕ), 𝒜 ⊆ powersetCard a X → ℬ ⊆ powersetCard a X →
    𝒜.Nonempty → ℬ.Nonempty → Cross 𝒜 ℬ →
    #𝒜 + #ℬ ≤ m.choose a - (m - a).choose a + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro X hX a ha1 ham
  rcases Nat.eq_or_lt_of_le ham with hm | hm
  · -- base case
    intro 𝒜 ℬ h𝒜 hℬ _ _ hc
    have := cross_bound_base (hX.trans hm.symm) h𝒜 hℬ hc
    rw [← hm, show 2 * a - a = a by omega, Nat.choose_self]
    omega
  have hXne : X.Nonempty := by rw [← card_pos]; omega
  set z := X.max' hXne with hz
  have hzX : z ∈ X := X.max'_mem hXne
  have hY : #(X.erase z) = m - 1 := by rw [card_erase_of_mem hzX, hX]
  suffices key : ∀ W, ∀ 𝒜 ℬ : Finset (Finset ℕ), 𝒜 ⊆ powersetCard a X → ℬ ⊆ powersetCard a X →
      𝒜.Nonempty → ℬ.Nonempty → Cross 𝒜 ℬ → fwt 𝒜 + fwt ℬ = W →
      #𝒜 + #ℬ ≤ m.choose a - (m - a).choose a + 1 from
    fun 𝒜 ℬ h𝒜 hℬ h𝒜n hℬn hc => key _ 𝒜 ℬ h𝒜 hℬ h𝒜n hℬn hc rfl
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ihW =>
  intro 𝒜 ℬ h𝒜 hℬ h𝒜n hℬn hc hW
  by_cases hmov : ∃ y ∈ X.erase z, sh y z 𝒜 ≠ 𝒜 ∨ sh y z ℬ ≠ ℬ
  · obtain ⟨y, hy, hne⟩ := hmov
    have hyz : y < z := lt_max_of_mem_erase hXne hy
    have hyX : y ∈ X := mem_of_mem_erase hy
    have hlt : fwt (sh y z 𝒜) + fwt (sh y z ℬ) < W := by
      rw [← hW]
      rcases hne with hne | hne
      · have := fwt_sh_lt hyz hne; have := fwt_sh_le hyz ℬ; omega
      · have := fwt_sh_lt hyz hne; have := fwt_sh_le hyz 𝒜; omega
    have := ihW _ hlt (sh y z 𝒜) (sh y z ℬ) (sh_subset_powersetCard hyX h𝒜)
      (sh_subset_powersetCard hyX hℬ) (sh_nonempty h𝒜n) (sh_nonempty hℬn) hc.sh rfl
    rwa [card_sh, card_sh] at this
  push Not at hmov
  have hfix𝒜 : ∀ y ∈ X.erase z, sh y z 𝒜 = 𝒜 := fun y hy => (hmov y hy).1
  have hfixℬ : ∀ y ∈ X.erase z, sh y z ℬ = ℬ := fun y hy => (hmov y hy).2
  -- the low parts are nonempty
  have low_ne : ∀ 𝒞 : Finset (Finset ℕ), 𝒞 ⊆ powersetCard a X → 𝒞.Nonempty →
      (∀ y ∈ X.erase z, sh y z 𝒞 = 𝒞) → (low z 𝒞).Nonempty := by
    intro 𝒞 h𝒞 h𝒞n hfix
    obtain ⟨A, hA⟩ := h𝒞n
    have hA' := mem_powersetCard.1 (h𝒞 hA)
    by_cases hzA : z ∈ A
    · obtain ⟨y, hyX, hyA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := X)
        (by rw [hA'.2, hX]; omega)
      have hyz : y ≠ z := fun e => hyA (e ▸ hzA)
      have hA2 := shift_mem_of_fixed (hfix y (mem_erase.2 ⟨hyz, hyX⟩)) hA hyA hzA
      refine ⟨_, mem_filter.2 ⟨hA2, ?_⟩⟩
      rw [mem_insert, mem_erase]
      rintro (h | ⟨h, -⟩)
      · exact hyz h.symm
      · exact h rfl
    · exact ⟨A, mem_filter.2 ⟨hA, hzA⟩⟩
  have h𝒜0 := low_ne 𝒜 h𝒜 h𝒜n hfix𝒜
  have hℬ0 := low_ne ℬ hℬ hℬn hfixℬ
  have hIH0 := ihm (m - 1) (by omega) (X.erase z) hY a ha1 (by omega) (low z 𝒜) (low z ℬ)
    (low_subset h𝒜) (low_subset hℬ) h𝒜0 hℬ0 (hc.mono (filter_subset _ _) (filter_subset _ _))
  have hsplit𝒜 := card_low_add_high z 𝒜
  have hsplitℬ := card_low_add_high z ℬ
  have hc10 : Cross (high z 𝒜) (low z ℬ) := cross_high_low hc
  have hc01 : Cross (high z ℬ) (low z 𝒜) := cross_high_low hc.symm
  -- binomial identities
  have hP : m.choose a = (m - 1).choose a + (m - 1).choose (a - 1) := by
    have := Nat.choose_succ_succ' (m - 1) (a - 1)
    rw [show m - 1 + 1 = m by omega, show a - 1 + 1 = a by omega] at this
    rw [this]; ring
  have hQ : (m - a).choose a = (m - 1 - a).choose a + (m - 1 - a).choose (a - 1) := by
    have := Nat.choose_succ_succ' (m - 1 - a) (a - 1)
    rw [show m - 1 - a + 1 = m - a by omega, show a - 1 + 1 = a by omega] at this
    rw [this]; ring
  have hm1 : (m - 1 - a).choose a ≤ (m - 1).choose a := Nat.choose_le_choose _ (by omega)
  have hm2 : (m - 1 - a).choose (a - 1) ≤ (m - 1).choose (a - 1) :=
    Nat.choose_le_choose _ (by omega)
  -- a bound for a high part when the other high part is empty
  have high_bound : ∀ 𝒞 𝒟 : Finset (Finset ℕ), 𝒞 ⊆ powersetCard a X → (low z 𝒟).Nonempty →
      Cross (high z 𝒞) (low z 𝒟) → 𝒟 ⊆ powersetCard a X →
      #(high z 𝒞) ≤ (m - 1).choose (a - 1) - (m - 1 - a).choose (a - 1) := by
    intro 𝒞 𝒟 h𝒞 hD0 hcr h𝒟
    obtain ⟨B, hB⟩ := hD0
    have hB' := mem_powersetCard.1 (low_subset h𝒟 hB)
    have hsub : high z 𝒞 ⊆ (powersetCard (a - 1) (X.erase z)).filter
        (fun D => (D ∩ B).Nonempty) :=
      fun C hC => mem_filter.2 ⟨high_subset h𝒞 hC, hcr C hC B hB⟩
    have := card_le_card hsub
    rwa [card_meeting hB'.1, hY, hB'.2] at this
  by_cases hA1 : (high z 𝒜).Nonempty
  · by_cases hB1 : (high z ℬ).Nonempty
    · -- both high parts are nonempty: they are cross-intersecting
      have hc11 : Cross (high z 𝒜) (high z ℬ) := by
        intro C hC D hD
        obtain ⟨A, hA, hzA, rfl⟩ := mem_high.1 hC
        obtain ⟨B, hB, hzB, rfl⟩ := mem_high.1 hD
        exact meet_erase_of_fixed hc hfixℬ hA hB hzA hzB
          (card_union_lt_of_mem (mem_powersetCard.1 (h𝒜 hA)).2 (mem_powersetCard.1 (hℬ hB)).2
            hzA hzB (by omega))
      rcases Nat.eq_or_lt_of_le ha1 with ha | ha
      · exfalso
        obtain ⟨C, hC⟩ := hA1
        obtain ⟨D, hD⟩ := hB1
        have hC0 := (mem_powersetCard.1 (high_subset h𝒜 hC)).2
        rw [← ha, Nat.sub_self, card_eq_zero] at hC0
        obtain ⟨w, hw⟩ := hc11 C hC D hD
        rw [hC0] at hw; simp at hw
      · have hIH1 := ihm (m - 1) (by omega) (X.erase z) hY (a - 1) (by omega) (by omega)
          (high z 𝒜) (high z ℬ) (high_subset h𝒜) (high_subset hℬ) hA1 hB1 hc11
        rw [show m - 1 - (a - 1) = m - a by omega] at hIH1
        have hR : (m - a).choose (a - 1) =
            (m - 1 - a).choose (a - 1) + (m - 1 - a).choose (a - 2) := by
          have := Nat.choose_succ_succ' (m - 1 - a) (a - 2)
          rw [show m - 1 - a + 1 = m - a by omega, show a - 2 + 1 = a - 1 by omega] at this
          rw [this]; ring
        have hU : 0 < (m - 1 - a).choose (a - 2) := Nat.choose_pos (by omega)
        have hm3 : (m - a).choose (a - 1) ≤ (m - 1).choose (a - 1) :=
          Nat.choose_le_choose _ (by omega)
        omega
    · rw [not_nonempty_iff_eq_empty] at hB1
      rw [hB1, card_empty] at hsplitℬ
      have := high_bound 𝒜 ℬ h𝒜 hℬ0 hc10 hℬ
      omega
  · rw [not_nonempty_iff_eq_empty] at hA1
    rw [hA1, card_empty] at hsplit𝒜
    have := high_bound ℬ 𝒜 hℬ h𝒜0 hc01 h𝒜
    omega

end HiltonMilner
