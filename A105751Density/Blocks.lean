import Mathlib

/-!
# Block-counting lemma (step 4 of the density-one argument)

If `S ⊆ [0, N)` then `|S| ≤ N / H + 1 + Σ_{h=1}^{H-1} #{s ∈ S : s + h ∈ S}`.
-/

namespace A105751Density

open Finset

theorem block_count (S : Finset ℕ) (N H : ℕ) (hH : 0 < H) (hS : ∀ s ∈ S, s < N) :
    S.card ≤ N / H + 1 + ∑ h ∈ Ico 1 H, (S.filter (fun s => s + h ∈ S)).card := by
  classical
  -- S1: elements that are the largest element of S in their block
  set S1 := S.filter (fun s => ∀ t ∈ S, s < t → t / H ≠ s / H) with hS1
  set S2 := S.filter (fun s => ¬ ∀ t ∈ S, s < t → t / H ≠ s / H) with hS2
  have hsplit : S.card = S1.card + S2.card := by
    rw [hS1, hS2]; exact (card_filter_add_card_filter_not _).symm
  have h1 : S1.card ≤ N / H + 1 := by
    have hinj : Set.InjOn (fun s => s / H) (S1 : Set ℕ) := by
      intro x hx y hy hxy
      simp only [hS1, coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hx.2 y hy.1 hlt hxy.symm
      · exact hy.2 x hx.1 hlt hxy
    have hmaps : ∀ s ∈ S1, s / H ∈ range (N / H + 1) := by
      intro s hs
      simp only [hS1, mem_filter] at hs
      have := hS s hs.1
      simp only [mem_range]
      have : s / H ≤ N / H := Nat.div_le_div_right (le_of_lt this)
      omega
    calc S1.card = (S1.image (fun s => s / H)).card := (card_image_of_injOn hinj).symm
      _ ≤ (range (N / H + 1)).card := card_le_card (by
          intro x hx; rw [mem_image] at hx; obtain ⟨s, hs, rfl⟩ := hx; exact hmaps s hs)
      _ = N / H + 1 := card_range _
  have h2 : S2.card ≤ ∑ h ∈ Ico 1 H, (S.filter (fun s => s + h ∈ S)).card := by
    refine le_trans (card_le_card ?_) card_biUnion_le
    intro s hs
    simp only [hS2, mem_filter, not_forall, not_not] at hs
    obtain ⟨hsS, t, htS, hst, hdiv⟩ := hs
    rw [mem_biUnion]
    refine ⟨t - s, ?_, ?_⟩
    · rw [mem_Ico]
      constructor
      · omega
      · -- same block ⇒ gap < H
        have h1 := Nat.div_add_mod t H
        have h2 := Nat.div_add_mod s H
        have h3 := Nat.mod_lt t hH
        have h4 := Nat.mod_lt s hH
        rw [hdiv] at h1
        omega
    · rw [mem_filter]
      refine ⟨hsS, ?_⟩
      have : s + (t - s) = t := by omega
      rw [this]; exact htS
  omega

end A105751Density
