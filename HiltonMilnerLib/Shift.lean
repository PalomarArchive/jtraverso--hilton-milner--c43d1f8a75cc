/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Shifting of set families

For `y z : ℕ`, the shift `sh y z` replaces `z` by `y` in every member that contains `z` but not
`y`, unless the result is already in the family (this is Mathlib's UV-compression with `u = {y}`,
`v = {z}`). Shifting preserves the size of a family, uniformity, and the cross-intersecting
property, and strictly decreases the total weight `∑ A, ∑ x ∈ A, x` when `y < z` and it changes
the family.
-/

@[expose] public section

open Finset

namespace HiltonMilner

/-- Every member of `𝒜` meets every member of `ℬ`. -/
def Cross (𝒜 ℬ : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A ∩ B).Nonempty

lemma Cross.symm {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ) : Cross ℬ 𝒜 :=
  fun B hB A hA => by rw [inter_comm]; exact h A hA B hB

lemma Cross.mono {𝒜 ℬ 𝒜' ℬ' : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜)
    (hℬ : ℬ' ⊆ ℬ) : Cross 𝒜' ℬ' :=
  fun A hA B hB => h A (h𝒜 hA) B (hℬ hB)

/-- The weight of a set. -/
def wt (A : Finset ℕ) : ℕ := ∑ x ∈ A, x

/-- The weight of a family. -/
def fwt (𝒜 : Finset (Finset ℕ)) : ℕ := ∑ A ∈ 𝒜, wt A

/-- The shift of a single set. -/
def shiftSet (y z : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if y ∉ A ∧ z ∈ A then insert y (A.erase z) else A

/-- The shift of a family. -/
abbrev sh (y z : ℕ) (𝒜 : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  UV.compression ({y} : Finset ℕ) {z} 𝒜

lemma compress_eq (y z : ℕ) (A : Finset ℕ) :
    UV.compress ({y} : Finset ℕ) {z} A = shiftSet y z A := by
  unfold UV.compress shiftSet
  by_cases h : y ∉ A ∧ z ∈ A
  · have hyz : y ≠ z := fun e => h.1 (e ▸ h.2)
    rw [ite_eq_left ⟨Finset.disjoint_singleton_left.2 h.1, Finset.singleton_subset_iff.2 h.2⟩,
      ite_eq_left h]
    ext x
    simp only [Finset.sup_eq_union, mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨hx | hx, hxz⟩
      · exact Or.inr ⟨hxz, hx⟩
      · exact Or.inl hx
    · rintro (hx | ⟨hxz, hx⟩)
      · exact ⟨Or.inr hx, hx ▸ hyz⟩
      · exact ⟨Or.inl hx, hxz⟩
  · rw [ite_eq_right, ite_eq_right h]
    rintro ⟨h1, h2⟩
    exact h ⟨Finset.disjoint_singleton_left.1 h1, Finset.singleton_subset_iff.1 h2⟩

lemma card_sh (y z : ℕ) (𝒜 : Finset (Finset ℕ)) : #(sh y z 𝒜) = #𝒜 :=
  UV.card_compression _ _ _

lemma shiftSet_mem_sh {y z : ℕ} {𝒜 : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ 𝒜) :
    shiftSet y z A ∈ sh y z 𝒜 := by
  rw [← compress_eq]; exact UV.compress_mem_compression hA

/-- Members of a shifted family: either kept (and their shift is in the family), or moved. -/
lemma mem_sh {y z : ℕ} {𝒜 : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ sh y z 𝒜 ↔ (A ∈ 𝒜 ∧ shiftSet y z A ∈ 𝒜) ∨
      (A ∉ 𝒜 ∧ ∃ B ∈ 𝒜, y ∉ B ∧ z ∈ B ∧ A = insert y (B.erase z)) := by
  rw [UV.mem_compression]
  simp only [compress_eq]
  constructor
  · rintro (h | ⟨hA, B, hB, hBA⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hA, B, hB, ?_⟩
      unfold shiftSet at hBA
      split_ifs at hBA with hc
      · exact ⟨hc.1, hc.2, hBA.symm⟩
      · exact absurd (hBA ▸ hB) hA
  · rintro (h | ⟨hA, B, hB, hy, hz, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨hA, B, hB, ?_⟩
      unfold shiftSet; rw [ite_eq_left ⟨hy, hz⟩]

lemma shiftSet_subset {y z : ℕ} {X A : Finset ℕ} (hy : y ∈ X) (hA : A ⊆ X) :
    shiftSet y z A ⊆ X := by
  unfold shiftSet
  split_ifs
  · exact insert_subset hy ((erase_subset _ _).trans hA)
  · exact hA

lemma card_shiftSet (y z : ℕ) (A : Finset ℕ) : #(shiftSet y z A) = #A := by
  unfold shiftSet
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => h.1 (mem_of_mem_erase h')), card_erase_of_mem h.2]
    have : 0 < #A := card_pos.2 ⟨z, h.2⟩
    omega
  · rfl

lemma sh_subset_powersetCard {y z a : ℕ} {X : Finset ℕ} {𝒜 : Finset (Finset ℕ)}
    (hy : y ∈ X) (h𝒜 : 𝒜 ⊆ powersetCard a X) : sh y z 𝒜 ⊆ powersetCard a X := by
  intro A hA
  rcases mem_sh.1 hA with ⟨hA, -⟩ | ⟨-, B, hB, hyB, hzB, rfl⟩
  · exact h𝒜 hA
  · have hB' := mem_powersetCard.1 (h𝒜 hB)
    have := card_shiftSet y z B
    unfold shiftSet at this
    rw [ite_eq_left ⟨hyB, hzB⟩] at this
    refine mem_powersetCard.2 ⟨?_, this.trans hB'.2⟩
    exact insert_subset hy ((erase_subset _ _).trans hB'.1)

/-- A kept member and a moved member still meet. -/
lemma cross_keep_move {y z : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ) {A B : Finset ℕ}
    (hA : A ∈ 𝒜) (hA' : shiftSet y z A ∈ 𝒜) (hB : B ∈ ℬ) (hyB : y ∉ B) (hzB : z ∈ B) :
    (A ∩ insert y (B.erase z)).Nonempty := by
  obtain ⟨w, hw⟩ := h A hA B hB
  rw [mem_inter] at hw
  by_cases hwz : w = z
  · subst hwz
    by_cases hyA : y ∈ A
    · exact ⟨y, mem_inter.2 ⟨hyA, mem_insert_self _ _⟩⟩
    · have hsA : shiftSet y w A = insert y (A.erase w) := by
        unfold shiftSet; rw [ite_eq_left ⟨hyA, hw.1⟩]
      rw [hsA] at hA'
      obtain ⟨u, hu⟩ := h _ hA' B hB
      rw [mem_inter, mem_insert, mem_erase] at hu
      rcases hu.1 with rfl | ⟨huw, huA⟩
      · exact absurd hu.2 hyB
      · exact ⟨u, mem_inter.2 ⟨huA, mem_insert_of_mem (mem_erase.2 ⟨huw, hu.2⟩)⟩⟩
  · exact ⟨w, mem_inter.2 ⟨hw.1, mem_insert_of_mem (mem_erase.2 ⟨hwz, hw.2⟩)⟩⟩

/-- Shifting both families preserves the cross-intersecting property. -/
lemma Cross.sh {y z : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ) :
    Cross (sh y z 𝒜) (sh y z ℬ) := by
  intro A hA B hB
  rcases mem_sh.1 hA with ⟨hA, hA'⟩ | ⟨-, A₀, hA₀, hyA, hzA, rfl⟩ <;>
    rcases mem_sh.1 hB with ⟨hB, hB'⟩ | ⟨-, B₀, hB₀, hyB, hzB, rfl⟩
  · exact h A hA B hB
  · exact cross_keep_move h hA hA' hB₀ hyB hzB
  · rw [inter_comm]; exact cross_keep_move h.symm hB hB' hA₀ hyA hzA
  · exact ⟨y, mem_inter.2 ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩

lemma wt_shift_lt {y z : ℕ} (hyz : y < z) {A : Finset ℕ} (hyA : y ∉ A) (hzA : z ∈ A) :
    wt (insert y (A.erase z)) < wt A := by
  unfold wt
  rw [sum_insert (fun h => hyA (mem_of_mem_erase h))]
  have := add_sum_erase A (fun x => x) hzA
  omega

/-- A shift that changes the family strictly decreases its weight. -/
lemma fwt_sh_lt {y z : ℕ} (hyz : y < z) {𝒜 : Finset (Finset ℕ)} (hne : sh y z 𝒜 ≠ 𝒜) :
    fwt (sh y z 𝒜) < fwt 𝒜 := by
  classical
  set c := UV.compress ({y} : Finset ℕ) {z}
  have hdef : sh y z 𝒜 = {a ∈ 𝒜 | c a ∈ 𝒜} ∪ {a ∈ 𝒜.image c | a ∉ 𝒜} := rfl
  have himg : {a ∈ 𝒜.image c | a ∉ 𝒜} = {a ∈ 𝒜 | c a ∉ 𝒜}.image c := by
    rw [filter_image]
  have hmove : ({a ∈ 𝒜 | c a ∉ 𝒜} : Finset _).Nonempty := by
    by_contra hem
    rw [not_nonempty_iff_eq_empty] at hem
    apply hne
    rw [hdef, himg, hem, image_empty, union_empty, filter_true_of_mem]
    intro a ha
    by_contra hca
    have : a ∈ ({a ∈ 𝒜 | c a ∉ 𝒜} : Finset _) := mem_filter.2 ⟨ha, hca⟩
    rw [hem] at this; simp at this
  unfold fwt
  rw [hdef, sum_union UV.compress_disjoint, himg, sum_image UV.compress_injOn]
  conv_rhs => rw [← filter_union_filter_not_eq (fun a => c a ∈ 𝒜) 𝒜,
    sum_union (disjoint_filter_filter_not _ _ _)]
  refine Nat.add_lt_add_left (sum_lt_sum_of_nonempty hmove fun a ha => ?_) _
  rw [mem_filter] at ha
  have hca : c a ≠ a := fun e => ha.2 (by rw [e]; exact ha.1)
  simp only [c, compress_eq] at hca ⊢
  unfold shiftSet at hca ⊢
  split_ifs at hca ⊢ with h
  · exact wt_shift_lt hyz h.1 h.2
  · exact absurd rfl hca

/-- In a family fixed by the shift, the shift of a member is a member. -/
lemma shift_mem_of_fixed {y z : ℕ} {𝒜 : Finset (Finset ℕ)} (hfix : sh y z 𝒜 = 𝒜) {A : Finset ℕ}
    (hA : A ∈ 𝒜) (hyA : y ∉ A) (hzA : z ∈ A) : insert y (A.erase z) ∈ 𝒜 := by
  have := shiftSet_mem_sh (y := y) (z := z) hA
  rw [hfix] at this
  unfold shiftSet at this
  rwa [ite_eq_left ⟨hyA, hzA⟩] at this

/-- In two families fixed by all shifts into the top element `z`, two members through `z` meet
outside `z`, provided their union is not the whole ground set. -/
lemma meet_erase_of_fixed {X : Finset ℕ} {z : ℕ} {𝒜 ℬ : Finset (Finset ℕ)} (h : Cross 𝒜 ℬ)
    (hfix : ∀ y ∈ X.erase z, sh y z ℬ = ℬ) {A B : Finset ℕ} (hA : A ∈ 𝒜) (hB : B ∈ ℬ)
    (hzA : z ∈ A) (hzB : z ∈ B) (hcard : #(A ∪ B) < #X) :
    (A.erase z ∩ B.erase z).Nonempty := by
  by_contra hdis
  rw [not_nonempty_iff_eq_empty] at hdis
  obtain ⟨y, hyX, hyAB⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hyz : y ≠ z := fun e => hyAB (e ▸ mem_union_left _ hzA)
  have hyB : y ∉ B := fun h => hyAB (mem_union_right _ h)
  have hyA : y ∉ A := fun h => hyAB (mem_union_left _ h)
  have hB' := shift_mem_of_fixed (hfix y (mem_erase.2 ⟨hyz, hyX⟩)) hB hyB hzB
  obtain ⟨u, hu⟩ := h A hA _ hB'
  rw [mem_inter, mem_insert, mem_erase] at hu
  rcases hu.2 with rfl | ⟨huz, huB⟩
  · exact hyA hu.1
  · have : u ∈ A.erase z ∩ B.erase z :=
      mem_inter.2 ⟨mem_erase.2 ⟨huz, hu.1⟩, mem_erase.2 ⟨huz, huB⟩⟩
    rw [hdis] at this; simp at this

end HiltonMilner
