import Mathlib
import A105751Density.Defs
import A105751Density.LTS_H1
import A105751Density.LTS_H2

/-! # Lower bound: (1-η) n ≤ (p-1) v_p(a n) eventually. -/

open Filter Topology

namespace A105751Density

/-- `log_p n = o(n)`, in the form needed. -/
theorem natLog_small (p : ℕ) (hp : 1 < p) (C : ℝ) (η : ℝ) (hη : 0 < η) :
    ∃ n0 : ℕ, ∀ n ≥ n0, C * ((Nat.log p n : ℝ) + 1) ≤ η * n := by
  rcases le_or_gt C 0 with hC | hC
  · exact ⟨0, fun n _ => le_trans (mul_nonpos_of_nonpos_of_nonneg hC (by positivity))
      (by positivity)⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).bound
    (c := η * Real.log 2 / (2 * C)) (by positivity)
  have hbig : ∀ᶠ n : ℕ in atTop, (2 * C / η : ℝ) ≤ n := by
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * C / η)
    exact eventually_atTop.mpr ⟨M, fun N hN => le_trans hM (by exact_mod_cast hN)⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hlo.and hbig)
  refine ⟨max n0 1, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hn0 n (le_trans (le_max_left _ _) hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  simp only [Function.comp, id, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg (Real.log_nonneg hn1), abs_of_nonneg (by linarith)] at h1
  -- Nat.log p n ≤ Nat.log 2 n ≤ logb 2 n = log n / log 2
  have hA : (Nat.log p n : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.log_anti_left (by norm_num) hp
  have hB : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    have := Real.natLog_le_logb n 2
    simpa [Real.logb] using this
  have hC' : Real.log n / Real.log 2 ≤ η / (2 * C) * n := by
    rw [div_le_iff₀ hl2]
    calc Real.log n ≤ η * Real.log 2 / (2 * C) * n := h1
      _ = η / (2 * C) * n * Real.log 2 := by ring
  have hD : C * 1 ≤ η / 2 * n := by
    rw [div_le_iff₀ hη] at h2; nlinarith
  have hE : C * (Nat.log p n : ℝ) ≤ η / 2 * n := by
    have := le_trans hA (le_trans hB hC')
    calc C * (Nat.log p n : ℝ) ≤ C * (η / (2 * C) * n) := by gcongr
      _ = η / 2 * n := by field_simp
  nlinarith

/-- Legendre + digit bound: n ≤ (p-1) v_p(n!) + (p-1)(log_p n + 1). -/
theorem legendre_lower (p n : ℕ) (hp : p.Prime) :
    n ≤ (p - 1) * padicValNat p n.factorial + (p - 1) * (Nat.log p n + 1) := by
  have hL := hp.sub_one_mul_multiplicity_factorial (n := n)
  rw [← Nat.padicValNat_def] at hL
  have hlen : (p.digits n).length ≤ Nat.log p n + 1 :=
    (Nat.digits_length_le_iff hp.one_lt n).mpr (Nat.lt_pow_succ_log_self hp.one_lt n)
  have hsum : (p.digits n).sum ≤ (p.digits n).length * (p - 1) := by
    have := List.sum_le_card_nsmul (p.digits n) (p - 1) (fun d hd => by
      have := Nat.digits_lt_base hp.one_lt hd; omega)
    simpa [smul_eq_mul] using this
  have hsum2 : (p.digits n).sum ≤ (p - 1) * (Nat.log p n + 1) := by
    calc (p.digits n).sum ≤ (p.digits n).length * (p - 1) := hsum
      _ ≤ (Nat.log p n + 1) * (p - 1) := Nat.mul_le_mul_right _ hlen
      _ = (p - 1) * (Nat.log p n + 1) := by ring
  have : (p.digits n).sum ≤ n := by
    have := Nat.digit_sum_le p n; exact this
  omega

theorem lower_bound' (p : ℕ) (hp : p.Prime) (h_mod : p % 4 = 1) :
    ∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
      (1 - η) * n ≤ ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) := by
  intro η hη
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n0, hn0⟩ := natLog_small p hp.one_lt ((p : ℝ) - 1) η hη
  refine ⟨max n0 4, fun n hn => ?_⟩
  have hne : a n ≠ 0 :=
    OMA.MollNonvanishing.a_ne_zero_of_three_lt n (by have := le_max_right n0 4; omega)
  have hdvd := OMA.MollFactorial.factorial_power_dvd_a hp h_mod n
  have hv : padicValNat p n.factorial ≤ padicValInt p (a n) :=
    ((padicValInt_dvd_iff _ _).mp hdvd).resolve_left hne
  have hleg := legendre_lower p n hp
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hlegR : (n : ℝ) ≤ ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ)
      + ((p : ℝ) - 1) * ((Nat.log p n : ℝ) + 1) := by
    have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by push_cast [Nat.cast_sub hp1]; ring
    have h := (Nat.cast_le (α := ℝ)).mpr hleg
    push_cast [Nat.cast_sub hp1] at h
    linarith
  have hvR : (padicValNat p n.factorial : ℝ) ≤ padicValInt p (a n) := by exact_mod_cast hv
  have hpm : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    linarith
  have hsmall := hn0 n (le_trans (le_max_left _ _) hn)
  nlinarith [mul_le_mul_of_nonneg_left hvR hpm]

end A105751Density
