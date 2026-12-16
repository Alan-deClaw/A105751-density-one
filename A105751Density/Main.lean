import Mathlib
import A105751Density.Abstract
import A105751Density.Defs
import A105751Density.Lower
import A105751Density.Excess

/-!
# Density-one form of Moll's conjecture 5.5(ii) for OEIS A105751

`a` is copied verbatim from formal-conjectures `FormalConjectures/OEIS/105751.lean`.

Main result (`density_one`): for p ≡ 1 mod 4 and ε > 0, the set of n with
`|(p-1) v_p(a n) / n - 1| > ε` has density 0.

It is fully proved (no `sorry`; `#print axioms` = propext, Classical.choice, Quot.sound) from:
* `lower_bound`    : via Left to Solve's `factorial_power_dvd_a` / `a_ne_zero_of_three_lt` (Lower.lean)
* `excess_exists`  : split valuations (SplitVal), pair lemma with integer roots of -1 (PairInt,
  Excess.tie_pair_dvd), periodicity, and root density of the fixed nonzero polynomial
  `B_h = Im ∏ (1+(X+k+1)i)` modulo p^E (PolyRoot.poly_root_density, induction on degree via f').
-/

open Complex Filter Topology Finset

namespace A105751Density


/-- Arithmetic input (open in this Lean file; proved on paper in NOTES.md). -/
theorem lower_bound (p : ℕ) (hp : p.Prime) (h_mod : p % 4 = 1) :
    ∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
      (1 - η) * n ≤ ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) :=
  lower_bound' p hp h_mod

/-- Arithmetic input: existence of the excess function with the two properties used. -/
theorem excess_exists (p : ℕ) (hp : p.Prime) (h_mod : p % 4 = 1) :
    ∃ e : ℕ → ℕ,
      (∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
        ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) ≤ (1 + η) * n + ((p : ℝ) - 1) * e n) ∧
      (∀ h : ℕ, 1 ≤ h → ∀ δ : ℝ, 0 < δ → ∃ E0 : ℕ, ∀ E ≥ E0,
        ∀ᶠ N in atTop, (pairCnt e E h N : ℝ) ≤ δ * N) := by
  exact excess_exists' hp h_mod

/-- Density-one version of `OeisA105751.conjecture.variants.moll_p_mod_4_eq_1`
(modulo the two arithmetic inputs above). -/
theorem density_one (p : ℕ) (hp : p.Prime) (h_mod : p % 4 = 1) (ε δ : ℝ) (hε : 0 < ε)
    (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ((((range N).filter (fun n : ℕ =>
        ε * n < |((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n|)).card : ℕ) : ℝ) ≤ δ * N := by
  classical
  obtain ⟨e, hup, hpairs⟩ := excess_exists p hp h_mod
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  obtain ⟨E, hE⟩ := abstract_density e hpairs (δ / 2) (by positivity)
  obtain ⟨n0, hn0⟩ := hup (ε / 2) (by positivity)
  obtain ⟨n1, hn1⟩ := lower_bound p hp h_mod ε hε
  obtain ⟨n2, hn2⟩ := exists_nat_gt (2 * ((p : ℝ) - 1) * E / ε)
  set M := max n0 (max n1 n2) with hM
  -- for n ≥ M, exceptional ⇒ E ≤ e n
  have key : ∀ n ≥ M, ε * n < |((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n| → E ≤ e n := by
    intro n hn hex
    have hn0' : n ≥ n0 := le_trans (le_max_left _ _) hn
    have hn1' : n ≥ n1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2' : n ≥ n2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have u := hn0 n hn0'
    have l := hn1 n hn1'
    have hnR : (n2 : ℝ) ≤ n := by exact_mod_cast hn2'
    by_contra hlt
    push_neg at hlt
    have heR : (e n : ℝ) + 1 ≤ E := by exact_mod_cast hlt
    have hpos : ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n ≥ -(ε * n) := by nlinarith
    rcases abs_cases (((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at hex
      -- ε n < (p-1) e n + (ε/2) n  ⇒  (ε/2) n < (p-1) e n < (p-1) E
      have : ε / 2 * n < ((p : ℝ) - 1) * E := by nlinarith
      have h2 : 2 * ((p : ℝ) - 1) * E / ε < n := lt_of_lt_of_le hn2 hnR
      rw [div_lt_iff₀ hε] at h2
      nlinarith
    · rw [h1] at hex; linarith
  have hMsmall : ∀ᶠ N : ℕ in atTop, (M : ℝ) ≤ δ / 2 * N := by
    obtain ⟨K, hK⟩ := exists_nat_ge (2 * M / δ)
    refine eventually_atTop.mpr ⟨K, fun N hN => ?_⟩
    have : (2 * M / δ : ℝ) ≤ N := le_trans hK (by exact_mod_cast hN)
    rw [div_le_iff₀ hδ] at this; linarith
  filter_upwards [hE, hMsmall] with N hN hMN
  have hsub : (range N).filter (fun n : ℕ =>
        ε * n < |((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n|)
      ⊆ range M ∪ (range N).filter (fun n => E ≤ e n) := by
    intro n hn
    simp only [mem_filter, mem_range, mem_union] at hn ⊢
    by_cases hnM : n < M
    · exact Or.inl hnM
    · exact Or.inr ⟨hn.1, key n (by omega) hn.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hc
  have hcR : ((((range N).filter (fun n : ℕ =>
        ε * n < |((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) - n|)).card : ℕ) : ℝ)
      ≤ M + (cnt e E N : ℝ) := by
    unfold cnt; exact_mod_cast hc
  linarith

end A105751Density
