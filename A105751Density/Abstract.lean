import Mathlib
import A105751Density.Blocks

/-!
# Abstract density lemma (steps 3–4 of the density-one argument)

For any `e : ℕ → ℕ`: if for every gap `h ≥ 1` the pairs `n, n+h` with `e n ≥ E` and
`e (n+h) ≥ E` have density → 0 as `E → ∞`, then so do the `n` with `e n ≥ E`.
-/

namespace A105751Density

open Finset Filter

def cnt (e : ℕ → ℕ) (E N : ℕ) : ℕ := ((range N).filter (fun n => E ≤ e n)).card

def pairCnt (e : ℕ → ℕ) (E h N : ℕ) : ℕ :=
  ((range N).filter (fun n => E ≤ e n ∧ E ≤ e (n + h))).card

theorem cnt_le_blocks (e : ℕ → ℕ) (E N H : ℕ) (hH : 0 < H) :
    cnt e E N ≤ N / H + 1 + ∑ h ∈ Ico 1 H, pairCnt e E h N := by
  classical
  have hb := block_count ((range N).filter (fun n => E ≤ e n)) N H hH (by
    intro s hs; simp only [mem_filter, mem_range] at hs; exact hs.1)
  refine le_trans hb ?_
  unfold cnt at *
  gcongr with h hh
  unfold pairCnt
  apply card_le_card
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨hn.1.1, hn.1.2, hn.2.2⟩

theorem abstract_density (e : ℕ → ℕ)
    (hyp : ∀ h : ℕ, 1 ≤ h → ∀ δ : ℝ, 0 < δ → ∃ E0 : ℕ, ∀ E ≥ E0,
      ∀ᶠ N in atTop, (pairCnt e E h N : ℝ) ≤ δ * N) :
    ∀ δ : ℝ, 0 < δ → ∃ E : ℕ, ∀ᶠ N in atTop, (cnt e E N : ℝ) ≤ δ * N := by
  intro δ hδ
  obtain ⟨H, hH⟩ := exists_nat_gt (3 / δ)
  have hHpos : (0 : ℝ) < H := lt_trans (by positivity) hH
  have hH0 : 0 < H := by exact_mod_cast hHpos
  have hδ' : 0 < δ / (3 * H) := by positivity
  -- choose thresholds for each gap
  have hyp' : ∀ h : ℕ, ∃ E0 : ℕ, 1 ≤ h → ∀ E ≥ E0,
      ∀ᶠ N in atTop, (pairCnt e E h N : ℝ) ≤ δ / (3 * H) * N := by
    intro h
    by_cases h1 : 1 ≤ h
    · obtain ⟨E0, hE0⟩ := hyp h h1 _ hδ'
      exact ⟨E0, fun _ => hE0⟩
    · exact ⟨0, fun h' => absurd h' h1⟩
  choose E0 hE0 using hyp'
  refine ⟨(range H).sup E0, ?_⟩
  have hall : ∀ᶠ N in atTop, ∀ h ∈ Ico 1 H,
      (pairCnt e ((range H).sup E0) h N : ℝ) ≤ δ / (3 * H) * N := by
    rw [eventually_all_finset]
    intro h hh
    rw [mem_Ico] at hh
    exact hE0 h hh.1 _ (le_sup (f := E0) (mem_range.mpr hh.2))
  have hbig : ∀ᶠ N : ℕ in atTop, (3 / δ : ℝ) ≤ N := by
    obtain ⟨M, hM⟩ := exists_nat_ge (3 / δ)
    exact eventually_atTop.mpr ⟨M, fun N hN => le_trans hM (by exact_mod_cast hN)⟩
  filter_upwards [hall, hbig] with N hN hN3
  have hb := cnt_le_blocks e ((range H).sup E0) N H hH0
  have hbR : (cnt e ((range H).sup E0) N : ℝ) ≤ (N / H : ℕ) + 1 +
      ∑ h ∈ Ico 1 H, (pairCnt e ((range H).sup E0) h N : ℝ) := by exact_mod_cast hb
  have hdiv : ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / H := Nat.cast_div_le
  have hsum : ∑ h ∈ Ico 1 H, (pairCnt e ((range H).sup E0) h N : ℝ)
      ≤ ∑ h ∈ Ico 1 H, δ / (3 * H) * N := sum_le_sum hN
  have hsum2 : ∑ h ∈ Ico 1 H, δ / (3 * H) * (N : ℝ) ≤ δ / 3 * N := by
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc ((H - 1 : ℕ) : ℝ) * (δ / (3 * H) * N) ≤ H * (δ / (3 * H) * N) := by
          apply mul_le_mul_of_nonneg_right this; positivity
      _ = δ / 3 * N := by field_simp
  have hNH : (N : ℝ) / H ≤ δ / 3 * N := by
    rw [div_le_iff₀ hHpos]
    have : 3 / δ < H := hH
    have h3 : 3 < δ * H := by rwa [div_lt_iff₀ hδ, mul_comm] at this
    nlinarith [(by positivity : (0:ℝ) ≤ N)]
  have h1 : (1 : ℝ) ≤ δ / 3 * N := by
    rw [div_le_iff₀ hδ] at hN3
    linarith
  linarith
end A105751Density
