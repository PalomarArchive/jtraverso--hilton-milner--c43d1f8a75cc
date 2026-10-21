/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import HiltonMilnerLib.CrossIntersecting

/-!
# The Hilton–Milner bound over a finite ground set of naturals

`HiltonMilner.hm_bound`: for `k ≥ 2` and a ground set `X ⊆ ℕ` with `|X| = n ≥ 2k`, every
intersecting family of `k`-subsets of `X` such that no element of `X` lies in all of its members
has at most `C(n − 1, k − 1) − C(n − k − 1, k − 1) + 1` members.

The proof is by induction on `n` and on the weight of the family. Shift into the top element `z`
of `X`. If some shift makes the family trivial, every member meets the two elements of the shift
and the cross-intersecting bound applies; if the family is fixed by all shifts into `z`, split it
into the members avoiding `z` (a nontrivial intersecting family on `X \ {z}`) and the members
through `z` (an intersecting family of `(k − 1)`-sets), and use induction.
-/

@[expose] public section

open Finset

namespace HiltonMilner

/-- No element of `X` lies in every member of `𝒜`. -/
def NonTriv (X : Finset ℕ) (𝒜 : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ X, ∃ A ∈ 𝒜, x ∉ A

/-- The Hilton–Milner number. -/
def hmNum (n k : ℕ) : ℕ := (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1

lemma nonempty_of_nonTriv {X : Finset ℕ} {𝒜 : Finset (Finset ℕ)} (hX : X.Nonempty)
    (h : NonTriv X 𝒜) : 𝒜.Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨A, hA, -⟩ := h x hx
  exact ⟨A, hA⟩

/-- If a shift makes a nontrivial family trivial, every member meets the two shifted elements. -/
lemma meets_pair_of_sh_trivial {X : Finset ℕ} {y z : ℕ} {𝒜 : Finset (Finset ℕ)}
    (hnt : NonTriv X 𝒜) (htr : ¬ NonTriv X (sh y z 𝒜)) :
    ∀ A ∈ 𝒜, y ∈ A ∨ z ∈ A := by
  unfold NonTriv at htr
  push Not at htr
  obtain ⟨x, hxX, hx⟩ := htr
  -- `x` lies in every member of the shifted family
  have hall : ∀ A ∈ 𝒜, x ∈ shiftSet y z A := fun A hA => hx _ (shiftSet_mem_sh hA)
  by_cases hxy : x = y
  · subst hxy
    intro A hA
    have := hall A hA
    unfold shiftSet at this
    split_ifs at this with h
    · exact Or.inr h.2
    · exact Or.inl this
  · exfalso
    obtain ⟨A, hA, hxA⟩ := hnt x hxX
    have := hall A hA
    unfold shiftSet at this
    split_ifs at this with h
    · rw [mem_insert, mem_erase] at this
      rcases this with h' | ⟨hxz, hx'⟩
      · exact hxy h'
      · exact hxA hx'
    · exact hxA this

/-- The case where every member meets `{y, z}`. -/
lemma bound_of_meets_pair {X : Finset ℕ} {n k y z : ℕ} (hX : #X = n) (hk : 2 ≤ k)
    (hn : 2 * k + 1 ≤ n) (hyX : y ∈ X) (hzX : z ∈ X) (hyz : y ≠ z) {𝒜 : Finset (Finset ℕ)}
    (h𝒜 : 𝒜 ⊆ powersetCard k X) (hc : Cross 𝒜 𝒜) (hnt : NonTriv X 𝒜)
    (hmeet : ∀ A ∈ 𝒜, y ∈ A ∨ z ∈ A) : #𝒜 ≤ hmNum n k := by
  set Y := (X.erase z).erase y with hYdef
  have hY : #Y = n - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hyz, hyX⟩), card_erase_of_mem hzX, hX]; omega
  set 𝒜yz := 𝒜.filter (fun A => y ∈ A ∧ z ∈ A)
  set 𝒜y := 𝒜.filter (fun A => y ∈ A ∧ z ∉ A)
  set 𝒜z := 𝒜.filter (fun A => y ∉ A ∧ z ∈ A)
  have hsplit : #𝒜 = #𝒜yz + #𝒜y + #𝒜z := by
    have h1 := card_filter_add_card_filter_not (s := 𝒜) (fun A => y ∈ A)
    have h2 := card_filter_add_card_filter_not (s := 𝒜.filter (fun A => y ∈ A)) (fun A => z ∈ A)
    rw [filter_filter, filter_filter] at h2
    have h3 : 𝒜.filter (fun A => ¬ y ∈ A) = 𝒜z := by
      ext A; simp only [mem_filter, 𝒜z]
      constructor
      · rintro ⟨hA, hyA⟩; exact ⟨hA, hyA, (hmeet A hA).resolve_left hyA⟩
      · rintro ⟨hA, hyA, -⟩; exact ⟨hA, hyA⟩
    have e1 : 𝒜.filter (fun A => y ∈ A ∧ z ∈ A) = 𝒜yz := rfl
    have e2 : 𝒜.filter (fun A => y ∈ A ∧ ¬ z ∈ A) = 𝒜y := rfl
    rw [h3] at h1
    rw [e1, e2] at h2
    omega
  -- the members through both `y` and `z`
  have hyzb : #𝒜yz ≤ (n - 2).choose (k - 2) := by
    have hsub : 𝒜yz.image (fun A : Finset ℕ => (A.erase z).erase y) ⊆ powersetCard (k - 2) Y := by
      intro C hC
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
      rw [mem_filter] at hA
      have hA' := mem_powersetCard.1 (h𝒜 hA.1)
      refine mem_powersetCard.2 ⟨erase_subset_erase _ (erase_subset_erase _ hA'.1), ?_⟩
      rw [card_erase_of_mem (mem_erase.2 ⟨hyz, hA.2.1⟩), card_erase_of_mem hA.2.2, hA'.2]
      omega
    have hinj : Set.InjOn (fun A : Finset ℕ => (A.erase z).erase y) 𝒜yz := by
      intro A hA B hB hAB
      simp only [coe_filter, Set.mem_ofPred_eq, 𝒜yz] at hA hB
      simp only at hAB
      have hA1 : y ∈ A.erase z := mem_erase.2 ⟨hyz, hA.2.1⟩
      have hB1 : y ∈ B.erase z := mem_erase.2 ⟨hyz, hB.2.1⟩
      rw [← insert_erase hA.2.2, ← insert_erase hB.2.2, ← insert_erase hA1, ← insert_erase hB1,
        hAB]
    have := card_le_card hsub
    rwa [card_image_of_injOn hinj, card_powersetCard, hY] at this
  -- the members through exactly one of them: cross-intersecting families on `Y`
  set ℬy := 𝒜y.image (fun A : Finset ℕ => A.erase y)
  set ℬz := 𝒜z.image (fun A : Finset ℕ => A.erase z)
  have hcy : #ℬy = #𝒜y := by
    refine card_image_of_injOn fun A hA B hB hAB => ?_
    simp only [coe_filter, Set.mem_ofPred_eq, 𝒜y] at hA hB
    rw [← insert_erase hA.2.1, ← insert_erase hB.2.1]
    exact congrArg (insert y) hAB
  have hcz : #ℬz = #𝒜z := by
    refine card_image_of_injOn fun A hA B hB hAB => ?_
    simp only [coe_filter, Set.mem_ofPred_eq, 𝒜z] at hA hB
    rw [← insert_erase hA.2.2, ← insert_erase hB.2.2]
    exact congrArg (insert z) hAB
  have hℬy : ℬy ⊆ powersetCard (k - 1) Y := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    rw [mem_filter] at hA
    have hA' := mem_powersetCard.1 (h𝒜 hA.1)
    refine mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_erase_of_mem hA.2.1, hA'.2]⟩
    rw [mem_erase] at hx
    refine mem_erase.2 ⟨hx.1, mem_erase.2 ⟨?_, hA'.1 hx.2⟩⟩
    rintro rfl; exact hA.2.2 hx.2
  have hℬz : ℬz ⊆ powersetCard (k - 1) Y := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    rw [mem_filter] at hA
    have hA' := mem_powersetCard.1 (h𝒜 hA.1)
    refine mem_powersetCard.2 ⟨fun x hx => ?_, by rw [card_erase_of_mem hA.2.2, hA'.2]⟩
    rw [mem_erase] at hx
    refine mem_erase.2 ⟨?_, mem_erase.2 ⟨hx.1, hA'.1 hx.2⟩⟩
    rintro rfl; exact hA.2.1 hx.2
  have hcross : Cross ℬy ℬz := by
    intro C hC D hD
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hC
    obtain ⟨B, hB, rfl⟩ := mem_image.1 hD
    rw [mem_filter] at hA hB
    obtain ⟨w, hw⟩ := hc A hA.1 B hB.1
    rw [mem_inter] at hw
    refine ⟨w, mem_inter.2 ⟨mem_erase.2 ⟨?_, hw.1⟩, mem_erase.2 ⟨?_, hw.2⟩⟩⟩
    · rintro rfl; exact hB.2.1 hw.2
    · rintro rfl; exact hA.2.2 hw.1
  have hyne : ℬy.Nonempty := by
    obtain ⟨A, hA, hzA⟩ := hnt z hzX
    exact ⟨_, mem_image.2 ⟨A, mem_filter.2 ⟨hA, (hmeet A hA).resolve_right hzA, hzA⟩, rfl⟩⟩
  have hzne : ℬz.Nonempty := by
    obtain ⟨A, hA, hyA⟩ := hnt y hyX
    exact ⟨_, mem_image.2 ⟨A, mem_filter.2 ⟨hA, hyA, (hmeet A hA).resolve_left hyA⟩, rfl⟩⟩
  have hCI := cross_bound (n - 2) Y hY (k - 1) (by omega) (by omega) ℬy ℬz hℬy hℬz hyne hzne
    hcross
  rw [show n - 2 - (k - 1) = n - k - 1 by omega] at hCI
  have hP : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
    have := Nat.choose_succ_succ' (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    exact this
  have hm : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  unfold hmNum
  omega

/-- **The Hilton–Milner bound.** -/
theorem hm_bound (n : ℕ) : ∀ (k : ℕ), 2 ≤ k → 2 * k ≤ n → ∀ (X : Finset ℕ), #X = n →
    ∀ 𝒜 : Finset (Finset ℕ), 𝒜 ⊆ powersetCard k X → Cross 𝒜 𝒜 → NonTriv X 𝒜 →
    #𝒜 ≤ hmNum n k := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro k hk hkn X hX 𝒜 h𝒜 hc hnt
  have hXne : X.Nonempty := by rw [← card_pos]; omega
  have h𝒜n := nonempty_of_nonTriv hXne hnt
  rcases Nat.eq_or_lt_of_le hkn with hn | hn
  · -- `n = 2k`: the cross-intersecting bound with `𝒜 = ℬ`
    have := cross_bound n X hX k (by omega) hkn 𝒜 𝒜 h𝒜 h𝒜 h𝒜n h𝒜n hc
    have hP : (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
      have h3 := Nat.choose_succ_succ' (2 * k - 1) (k - 1)
      rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h3
      have h4 : (2 * k - 1).choose k = (2 * k - 1).choose (k - 1) := by
        rw [← Nat.choose_symm (show k - 1 ≤ 2 * k - 1 by omega)]
        congr 1; omega
      omega
    unfold hmNum
    rw [← hn, show 2 * k - k - 1 = k - 1 by omega, Nat.choose_self] at *
    rw [← hn] at this
    rw [show 2 * k - k = k by omega, Nat.choose_self] at this
    omega
  have hn1 : 2 * k + 1 ≤ n := hn
  set z := X.max' hXne with hz
  have hzX : z ∈ X := X.max'_mem hXne
  set Y := X.erase z with hYdef
  have hY : #Y = n - 1 := by rw [card_erase_of_mem hzX, hX]
  suffices key : ∀ W, ∀ 𝒜 : Finset (Finset ℕ), 𝒜 ⊆ powersetCard k X → Cross 𝒜 𝒜 →
      NonTriv X 𝒜 → fwt 𝒜 = W → #𝒜 ≤ hmNum n k from key _ 𝒜 h𝒜 hc hnt rfl
  intro W
  induction W using Nat.strong_induction_on with
  | _ W ihW =>
  intro 𝒜 h𝒜 hc hnt hW
  by_cases hmov : ∃ y ∈ Y, sh y z 𝒜 ≠ 𝒜
  · obtain ⟨y, hy, hne⟩ := hmov
    have hyz : y < z := lt_max_of_mem_erase hXne hy
    have hyX : y ∈ X := mem_of_mem_erase hy
    by_cases hnt' : NonTriv X (sh y z 𝒜)
    · have := ihW _ (hW ▸ fwt_sh_lt hyz hne) (sh y z 𝒜) (sh_subset_powersetCard hyX h𝒜) hc.sh
        hnt' rfl
      rwa [card_sh] at this
    · exact bound_of_meets_pair hX hk hn1 hyX hzX hyz.ne h𝒜 hc hnt
        (meets_pair_of_sh_trivial hnt hnt')
  push Not at hmov
  -- `𝒜` is fixed by every shift into `z`
  have hfix : ∀ y ∈ Y, sh y z 𝒜 = 𝒜 := hmov
  have hsplit := card_low_add_high z 𝒜
  -- the members avoiding `z`: a nontrivial intersecting family on `Y`
  have hlow : low z 𝒜 ⊆ powersetCard k Y := low_subset h𝒜
  have hlowc : Cross (low z 𝒜) (low z 𝒜) := hc.mono (filter_subset _ _) (filter_subset _ _)
  have hlownt : NonTriv Y (low z 𝒜) := by
    intro x hx
    have hxX : x ∈ X := mem_of_mem_erase hx
    have hxz : x ≠ z := ne_of_mem_erase hx
    obtain ⟨A, hA, hxA⟩ := hnt x hxX
    have hA' := mem_powersetCard.1 (h𝒜 hA)
    by_cases hzA : z ∈ A
    · obtain ⟨y, hyX, hyA⟩ := exists_mem_notMem_of_card_lt_card (s := insert x A) (t := X)
        (by have := card_insert_le x A; rw [hA'.2] at this; omega)
      have hyz : y ≠ z := fun e => hyA (mem_insert_of_mem (e ▸ hzA))
      have hyx : y ≠ x := fun e => hyA (e ▸ mem_insert_self _ _)
      have hyA' : y ∉ A := fun h => hyA (mem_insert_of_mem h)
      have hA2 := shift_mem_of_fixed (hfix y (mem_erase.2 ⟨hyz, hyX⟩)) hA hyA' hzA
      refine ⟨_, mem_filter.2 ⟨hA2, ?_⟩, ?_⟩
      · rw [mem_insert, mem_erase]
        rintro (h | ⟨h, -⟩)
        · exact hyz h.symm
        · exact h rfl
      · rw [mem_insert, mem_erase]
        rintro (h | ⟨-, h⟩)
        · exact hyx h.symm
        · exact hxA h
    · exact ⟨A, mem_filter.2 ⟨hA, hzA⟩, hxA⟩
  have hIH0 := ihn (n - 1) (by omega) k hk (by omega) Y hY (low z 𝒜) hlow hlowc hlownt
  unfold hmNum at hIH0
  rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - k - 1 = n - k - 2 by omega] at hIH0
  -- the members through `z`: an intersecting family of `(k - 1)`-sets on `Y`
  have hhigh : high z 𝒜 ⊆ powersetCard (k - 1) Y := high_subset h𝒜
  have hhighc : Cross (high z 𝒜) (high z 𝒜) := by
    intro C hC D hD
    obtain ⟨A, hA, hzA, rfl⟩ := mem_high.1 hC
    obtain ⟨B, hB, hzB, rfl⟩ := mem_high.1 hD
    exact meet_erase_of_fixed hc hfix hA hB hzA hzB
      (card_union_lt_of_mem (mem_powersetCard.1 (h𝒜 hA)).2 (mem_powersetCard.1 (h𝒜 hB)).2
        hzA hzB (by omega))
  have hcross : Cross (high z 𝒜) (low z 𝒜) := cross_high_low hc
  -- binomial identities
  have hP1 : (n - 1).choose (k - 1) = (n - 2).choose (k - 1) + (n - 2).choose (k - 2) := by
    have := Nat.choose_succ_succ' (n - 2) (k - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    rw [this]; ring
  have hP2 : (n - k - 1).choose (k - 1) =
      (n - k - 2).choose (k - 1) + (n - k - 2).choose (k - 2) := by
    have := Nat.choose_succ_succ' (n - k - 2) (k - 2)
    rw [show n - k - 2 + 1 = n - k - 1 by omega, show k - 2 + 1 = k - 1 by omega] at this
    rw [this]; ring
  have hm1 : (n - k - 2).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hm2 : (n - k - 2).choose (k - 2) ≤ (n - 2).choose (k - 2) :=
    Nat.choose_le_choose _ (by omega)
  -- the bound for the high part
  have hhb : #(high z 𝒜) ≤ (n - 2).choose (k - 2) - (n - k - 2).choose (k - 2) := by
    by_cases hhnt : NonTriv Y (high z 𝒜)
    · -- nontrivial: induction (impossible for `k = 2`)
      rcases Nat.eq_or_lt_of_le hk with hk2 | hk3
      · exfalso
        have hYne : Y.Nonempty := by rw [← card_pos]; omega
        obtain ⟨C, hC⟩ := nonempty_of_nonTriv hYne hhnt
        have hC' := mem_powersetCard.1 (hhigh hC)
        rw [← hk2] at hC'
        obtain ⟨p, rfl⟩ := card_eq_one.1 hC'.2
        obtain ⟨D, hD, hpD⟩ := hhnt p (hC'.1 (mem_singleton_self p))
        obtain ⟨w, hw⟩ := hhighc _ hC D hD
        rw [mem_inter, mem_singleton] at hw
        exact hpD (hw.1 ▸ hw.2)
      · have := ihn (n - 1) (by omega) (k - 1) (by omega) (by omega) Y hY (high z 𝒜) hhigh
          hhighc hhnt
        unfold hmNum at this
        rw [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega,
          show n - 1 - (k - 1) - 1 = n - k - 1 by omega] at this
        have hR : (n - k - 1).choose (k - 2) =
            (n - k - 2).choose (k - 2) + (n - k - 2).choose (k - 3) := by
          have := Nat.choose_succ_succ' (n - k - 2) (k - 3)
          rw [show n - k - 2 + 1 = n - k - 1 by omega, show k - 3 + 1 = k - 2 by omega] at this
          rw [this]; ring
        have hU : 0 < (n - k - 2).choose (k - 3) := Nat.choose_pos (by omega)
        have hm3 : (n - k - 1).choose (k - 2) ≤ (n - 2).choose (k - 2) :=
          Nat.choose_le_choose _ (by omega)
        omega
    · -- trivial: all members contain some `x`, and they meet a low member avoiding `x`
      unfold NonTriv at hhnt
      push Not at hhnt
      obtain ⟨x, hxY, hx⟩ := hhnt
      obtain ⟨B, hB, hxB⟩ := hlownt x hxY
      have hB' := mem_powersetCard.1 (hlow hB)
      set Y' := Y.erase x
      have hY' : #Y' = n - 2 := by rw [card_erase_of_mem hxY, hY]; omega
      have hBY' : B ⊆ Y' := fun w hw => mem_erase.2 ⟨fun e => hxB (e ▸ hw), hB'.1 hw⟩
      have hsub : (high z 𝒜).image (fun C : Finset ℕ => C.erase x) ⊆
          (powersetCard (k - 2) Y').filter (fun D => (D ∩ B).Nonempty) := by
        intro D hD
        obtain ⟨C, hC, rfl⟩ := mem_image.1 hD
        have hC' := mem_powersetCard.1 (hhigh hC)
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨erase_subset_erase _ hC'.1, ?_⟩, ?_⟩
        · rw [card_erase_of_mem (hx C hC), hC'.2]; omega
        · obtain ⟨w, hw⟩ := hcross C hC B hB
          rw [mem_inter] at hw
          exact ⟨w, mem_inter.2 ⟨mem_erase.2 ⟨fun e => hxB (e ▸ hw.2), hw.1⟩, hw.2⟩⟩
      have hinj : Set.InjOn (fun C : Finset ℕ => C.erase x) (high z 𝒜) := by
        intro C hC D hD hCD
        simp only at hCD
        rw [← insert_erase (hx C hC), ← insert_erase (hx D hD), hCD]
      have := card_le_card hsub
      rw [card_image_of_injOn hinj, card_meeting hBY', hY', hB'.2] at this
      rwa [show n - 2 - k = n - k - 2 by omega] at this
  unfold hmNum
  omega

end HiltonMilner
