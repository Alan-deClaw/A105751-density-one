import Mathlib
import A105751Density.Defs
import A105751Density.LTS_H1
import A105751Density.Abstract
import A105751Density.SplitVal
import A105751Density.Lower
import A105751Density.PairInt
import A105751Density.PolyRoot

/-!
# The excess function and the decomposition of `excess_exists`

Everything is phrased with ordinary integers: `rt p M` is an integer with `p^M ∣ r^2 + 1`
(a truncation of a p-adic square root of -1), `Pp/Pm` are the two "split" products, and
`gapPoly h E n` is the gap polynomial `∏_{k=1}^h (1+(n+k)r) - ∏_{k=1}^h (1-(n+k)r)` at `r = rt p E`.
-/

open Finset Filter

namespace A105751Density

variable {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 1)

/-- An integer square root of `-1` modulo `p^M`. -/
noncomputable def rt (M : ℕ) : ℤ :=
  Classical.choose (OMA.MollFactorial.exists_sq_add_one_dvd_prime_pow p hp h4 M)

theorem rt_spec (M : ℕ) : ((p ^ M : ℕ) : ℤ) ∣ (rt hp h4 M) ^ 2 + 1 :=
  Classical.choose_spec (OMA.MollFactorial.exists_sq_add_one_dvd_prime_pow p hp h4 M)

def Pp (r : ℤ) (n : ℕ) : ℤ := ∏ k ∈ range (n + 1), (1 + (k : ℤ) * r)
def Pm (r : ℤ) (n : ℕ) : ℤ := ∏ k ∈ range (n + 1), (1 - (k : ℤ) * r)

/-- The excess `e n`: on a tie of the two split valuations it is `v_p(a n) - v_p(P₊)`, else 0. -/
noncomputable def excess (n : ℕ) : ℕ :=
  let r := rt hp h4 (3 * n + 3)
  if padicValInt p (Pp r n) = padicValInt p (Pm r n) then
    padicValInt p (a n) - padicValInt p (Pp r n) else 0

/-- Gap polynomial evaluated at `n`, with the truncated root `rt p E`:
`∏_{k=1}^{h} (1+(n+k)r) - ∏_{k=1}^{h} (1-(n+k)r)` (indexed as `n+1+k`, `k < h`). -/
noncomputable def gapPoly (h E n : ℕ) : ℤ :=
  let r := rt hp h4 E
  (∏ k ∈ range h, (1 + ((n + 1 + k : ℕ) : ℤ) * r)) -
    ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * r)

include hp h4 in
theorem one_add_mul_ne_zero {K : ℕ} (hK : 1 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1)
    (k : ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) : 1 + k * (s * r) ≠ 0 := by
  intro h0
  have hu : r ∣ 1 := ⟨-(k * s), by linear_combination h0⟩
  have hr1 : r = 1 ∨ r = -1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hu) with h | h <;> simp [h]
  have h2 : ((p ^ K : ℕ) : ℤ) ∣ 2 := by rcases hr1 with h | h <;> simpa [h] using hr
  have h2' : p ^ K ∣ 2 := by exact_mod_cast h2
  have hpK : p ≤ p ^ K := Nat.le_self_pow (by omega) p
  have := Nat.le_of_dvd (by norm_num) h2'
  have := hp.two_le
  have : p % 4 = 1 := h4
  omega

include hp h4 in
theorem Pp_ne_zero {K : ℕ} (hK : 1 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) (n : ℕ) :
    Pp r n ≠ 0 := by
  unfold Pp
  rw [prod_ne_zero_iff]
  intro k _
  have := one_add_mul_ne_zero hp h4 hK r hr k 1 (Or.inl rfl)
  simpa using this

include hp h4 in
theorem Pm_ne_zero {K : ℕ} (hK : 1 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) (n : ℕ) :
    Pm r n ≠ 0 := by
  unfold Pm
  rw [prod_ne_zero_iff]
  intro k _
  have := one_add_mul_ne_zero hp h4 hK r hr k (-1) (Or.inr rfl)
  have e : (1 : ℤ) + (k : ℤ) * (-1 * r) = 1 - (k : ℤ) * r := by ring
  rw [e] at this; exact this

include hp h4 in
/-- Off ties, `v_p(a n)` is at most the smaller split valuation (PROVED). -/
theorem nontie_val (n K : ℕ) (hK : 1 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1)
    (hneq : padicValInt p (Pp r n) ≠ padicValInt p (Pm r n))
    (hmin : min (padicValInt p (Pp r n)) (padicValInt p (Pm r n)) < K) :
    padicValInt p (a n) ≤ min (padicValInt p (Pp r n)) (padicValInt p (Pm r n)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set m := min (padicValInt p (Pp r n)) (padicValInt p (Pm r n)) with hm
  by_contra hlt
  push_neg at hlt
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdA : (p : ℤ) ^ (m + 1) ∣ a n := by
    by_cases ha : a n = 0
    · rw [ha]; exact dvd_zero _
    · exact (padicValInt_dvd_iff (p := p) (m + 1) (a n)).mpr (Or.inr hlt)
  have hcmp := OMA.MollFactorial.two_mul_r_mul_a_sub_split_dvd n p K r hr
  have hcmp' : (p : ℤ) ^ (m + 1) ∣ 2 * r * a n - (Pp r n - Pm r n) := by
    have : (p : ℤ) ^ (m + 1) ∣ ((p ^ K : ℕ) : ℤ) := by
      push_cast; exact pow_dvd_pow _ (by omega)
    exact this.trans (by simpa [Pp, Pm] using hcmp)
  have hdiff : (p : ℤ) ^ (m + 1) ∣ Pp r n - Pm r n := by
    have := dvd_sub (dvd_mul_of_dvd_right hdA (2 * r)) hcmp'
    simpa using this
  have hP := Pp_ne_zero hp h4 hK r hr n
  have hM := Pm_ne_zero hp h4 hK r hr n
  rcases lt_or_gt_of_ne hneq with hl | hl
  · -- m = v(Pp) < v(Pm)
    have hmP : m = padicValInt p (Pp r n) := by rw [hm]; exact min_eq_left hl.le
    have hdM : (p : ℤ) ^ (m + 1) ∣ Pm r n :=
      (padicValInt_dvd_iff (p := p) (m + 1) _).mpr (Or.inr (by omega))
    have hdP : (p : ℤ) ^ (m + 1) ∣ Pp r n := by
      have := dvd_add hdiff hdM; simpa using this
    rcases (padicValInt_dvd_iff (p := p) (m + 1) _).mp hdP with h0 | h0
    · exact hP h0
    · omega
  · have hmM : m = padicValInt p (Pm r n) := by rw [hm]; exact min_eq_right hl.le
    have hdP : (p : ℤ) ^ (m + 1) ∣ Pp r n :=
      (padicValInt_dvd_iff (p := p) (m + 1) _).mpr (Or.inr (by omega))
    have hdM : (p : ℤ) ^ (m + 1) ∣ Pm r n := by
      have := dvd_sub hdP hdiff; simpa using this
    rcases (padicValInt_dvd_iff (p := p) (m + 1) _).mp hdM with h0 | h0
    · exact hM h0
    · omega

include hp h4 in
/-- The smaller split valuation is at most `(1+η) n/(p-1)` eventually — PROVED (via `split_val_bound`). -/
theorem split_val_upper :
    ∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
      ((p : ℝ) - 1) * (min (padicValInt p (Pp (rt hp h4 (3 * n + 3)) n))
        (padicValInt p (Pm (rt hp h4 (3 * n + 3)) n)) : ℕ) ≤ (1 + η) * n := by
  intro η hη
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n0, hn0⟩ := natLog_small p hp.one_lt (2 * ((p : ℝ) - 1)) η hη
  refine ⟨n0, fun n hn => ?_⟩
  set r := rt hp h4 (3 * n + 3)
  have hr := rt_spec hp h4 (3 * n + 3)
  have hnz : ∀ k : ℕ, (1 : ℤ) + k * r ≠ 0 := by
    intro k
    have := one_add_mul_ne_zero hp h4 (K := 3 * n + 3) (by omega) r hr k 1 (Or.inl rfl)
    simpa using this
  have hb := split_val_bound n (3 * n + 3) le_rfl r hr hnz
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hbR : ((p : ℝ) - 1) * (padicValInt p (Pp r n) : ℝ)
      ≤ n + ((p : ℝ) - 1) * (2 * (Nat.log p n : ℝ) + 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hb
    push_cast [Nat.cast_sub hp1] at h
    simpa [Pp] using h
  have hmin : ((min (padicValInt p (Pp r n)) (padicValInt p (Pm r n)) : ℕ) : ℝ)
      ≤ (padicValInt p (Pp r n) : ℝ) := by exact_mod_cast min_le_left _ _
  have hpm : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    linarith
  have hs := hn0 n hn
  nlinarith [mul_le_mul_of_nonneg_left hmin hpm]

/-- Upper bound with the excess — PROVED from `split_val_upper` and `nontie_val`. -/
theorem excess_upper_bound :
    ∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
      ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) ≤ (1 + η) * n + ((p : ℝ) - 1) * excess hp h4 n := by
  intro η hη
  obtain ⟨n0, hn0⟩ := split_val_upper hp h4 (min η 1) (lt_min hη one_pos)
  refine ⟨n0, fun n hn => ?_⟩
  have hb := hn0 n hn
  set r := rt hp h4 (3 * n + 3) with hrdef
  set vP := padicValInt p (Pp r n)
  set vM := padicValInt p (Pm r n)
  have hp5 : (5 : ℝ) ≤ p := by
    have := hp.two_le; have : p % 4 = 1 := h4
    have : 5 ≤ p := by omega
    exact_mod_cast this
  -- min < 3n+3
  have hminlt : min vP vM < 3 * n + 3 := by
    have h1 : ((min vP vM : ℕ) : ℝ) * 4 ≤ 2 * n := by
      have hη1 : min η 1 ≤ 1 := min_le_right _ _
      have hm0 : (0 : ℝ) ≤ ((min vP vM : ℕ) : ℝ) := by positivity
      nlinarith
    have : ((min vP vM : ℕ) : ℝ) < 3 * n + 3 := by nlinarith
    exact_mod_cast this
  have key : padicValInt p (a n) ≤ min vP vM + excess hp h4 n := by
    unfold excess
    simp only [← hrdef]
    by_cases ht : vP = vM
    · simp only [vP, vM] at ht
      rw [if_pos ht]
      have : min vP vM = vP := by simp [vP, vM, ht]
      omega
    · rw [if_neg ht]
      have := nontie_val hp h4 n (3 * n + 3) (by omega) r (rt_spec hp h4 _) ht hminlt
      omega
  have keyR : (padicValInt p (a n) : ℝ) ≤ ((min vP vM : ℕ) : ℝ) + excess hp h4 n := by
    exact_mod_cast key
  have hpm : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hb' : ((p : ℝ) - 1) * ((min vP vM : ℕ) : ℝ) ≤ (1 + η) * n := by
    have : (1 + min η 1) * (n : ℝ) ≤ (1 + η) * n := by
      have : min η 1 ≤ η := min_le_left _ _
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    exact le_trans hb this
  nlinarith [mul_le_mul_of_nonneg_left keyR hpm]

theorem Pm_eq_neg (r : ℤ) (n : ℕ) : Pm r n = ∏ k ∈ range (n + 1), (1 + (-(k : ℤ)) * r) := by
  unfold Pm; exact prod_congr rfl (fun k _ => by ring)

theorem Pp_eq (r : ℤ) (n : ℕ) : Pp r n = ∏ k ∈ range (n + 1), (1 + (k : ℤ) * r) := rfl

theorem Pp_split (r : ℤ) (n h : ℕ) :
    Pp r (n + h) = Pp r n * ∏ k ∈ range h, (1 + ((n + 1 + k : ℕ) : ℤ) * r) := by
  unfold Pp; rw [show n + h + 1 = (n + 1) + h by ring, prod_range_add]

theorem Pm_split (r : ℤ) (n h : ℕ) :
    Pm r (n + h) = Pm r n * ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * r) := by
  unfold Pm; rw [show n + h + 1 = (n + 1) + h by ring, prod_range_add]

include hp h4 in
theorem Pp_val_lt (m K : ℕ) (hK : 3 * m + 3 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) :
    padicValInt p (Pp r m) < K := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hnz : ∀ k : ℕ, (1 : ℤ) + k * r ≠ 0 := by
    intro k
    have := one_add_mul_ne_zero hp h4 (K := K) (by omega) r hr k 1 (Or.inl rfl)
    simpa using this
  have hb := split_val_bound m K hK r hr hnz
  have hlog := Nat.log_le_self p m
  have hp5 : 5 ≤ p := by have := hp.two_le; have : p % 4 = 1 := h4; omega
  by_contra hge
  push_neg at hge
  have : (p - 1) * K ≤ (p - 1) * padicValInt p (Pp r m) := Nat.mul_le_mul_left _ hge
  have h1 : (p - 1) * K ≥ (p - 1) * (3 * m + 3) := Nat.mul_le_mul_left _ hK
  have h2 : (p - 1) * (3 * m + 3) ≥ m + (p - 1) * (2 * m + 2) + 1 := by
    have : p - 1 ≥ 4 := by omega
    nlinarith
  have h3 : (p - 1) * (2 * Nat.log p m + 2) ≤ (p - 1) * (2 * m + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hb' : (p - 1) * padicValInt p (Pp r m) ≤ m + (p - 1) * (2 * Nat.log p m + 2) := by
    simpa [Pp] using hb
  omega

include hp h4 in
theorem Pm_val_lt (m K : ℕ) (hK : 3 * m + 3 ≤ K) (r : ℤ) (hr : ((p ^ K : ℕ) : ℤ) ∣ r ^ 2 + 1) :
    padicValInt p (Pm r m) < K := by
  have hr' : ((p ^ K : ℕ) : ℤ) ∣ (-r) ^ 2 + 1 := by simpa using hr
  have := Pp_val_lt hp h4 m K hK (-r) hr'
  have e : Pm r m = Pp (-r) m := by unfold Pm Pp; exact prod_congr rfl (fun k _ => by ring)
  rwa [e]

include hp h4 in
/-- Transfer of a tie (and the excess) from the root `rt (3m+3)` to any deeper root `R`. -/
theorem transfer (m M E : ℕ) (hE : 1 ≤ E) (hm : 3 * m + 3 ≤ M) (R : ℤ)
    (hR : (p : ℤ) ^ M ∣ R ^ 2 + 1) (he : E ≤ excess hp h4 m) :
    padicValInt p (Pp R m) = padicValInt p (Pm R m) ∧
      padicValInt p (Pp R m) + E ≤ padicValInt p (a m) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by have : p % 4 = 1 := h4; omega
  set K := 3 * m + 3 with hKdef
  set r := rt hp h4 K with hrdef
  have hr := rt_spec hp h4 K
  have hrZ : (p : ℤ) ^ K ∣ r ^ 2 + 1 := by exact_mod_cast hr
  have hRK : (p : ℤ) ^ K ∣ R ^ 2 + 1 := (pow_dvd_pow _ hm).trans hR
  have hRKn : ((p ^ K : ℕ) : ℤ) ∣ R ^ 2 + 1 := by exact_mod_cast hRK
  unfold excess at he
  simp only [← hKdef, ← hrdef] at he
  by_cases ht : padicValInt p (Pp r m) = padicValInt p (Pm r m)
  · rw [if_pos ht] at he
    have hval : padicValInt p (Pp r m) + E ≤ padicValInt p (a m) := by omega
    have l1 := Pp_val_lt hp h4 m K le_rfl r hr
    have l2 := Pm_val_lt hp h4 m K le_rfl r hr
    have nz1 := Pp_ne_zero hp h4 (K := K) (by omega) r hr m
    have nz2 := Pm_ne_zero hp h4 (K := K) (by omega) r hr m
    have nz3 := Pp_ne_zero hp h4 (K := K) (by omega) R hRKn m
    have nz4 := Pm_ne_zero hp h4 (K := K) (by omega) R hRKn m
    rcases sqrt_pm hp2 K r R hrZ hRK with hd | hd
    · have c1 : (p : ℤ) ^ K ∣ Pp r m - Pp R m := by
        rw [Pp_eq, Pp_eq]; exact prod_congr_root K r R hd _ _
      have c2 : (p : ℤ) ^ K ∣ Pm r m - Pm R m := by
        rw [Pm_eq_neg, Pm_eq_neg]; exact prod_congr_root K r R hd _ _
      have v1 := val_congr K _ _ nz1 nz3 c1 l1
      have v2 := val_congr K _ _ nz2 nz4 c2 l2
      refine ⟨by rw [v1, v2, ht], by rw [v1]; exact hval⟩
    · have hd' : (p : ℤ) ^ K ∣ r - (-R) := by simpa using hd
      have c1 : (p : ℤ) ^ K ∣ Pp r m - Pm R m := by
        rw [Pp_eq, Pm_eq_neg]
        have := prod_congr_root K r (-R) hd' (range (m + 1)) (fun k => (k : ℤ))
        have e : ∏ k ∈ range (m + 1), (1 + (k : ℤ) * -R) =
            ∏ k ∈ range (m + 1), (1 + (-(k : ℤ)) * R) := prod_congr rfl (fun k _ => by ring)
        rwa [e] at this
      have c2 : (p : ℤ) ^ K ∣ Pm r m - Pp R m := by
        rw [Pm_eq_neg, Pp_eq]
        have := prod_congr_root K r (-R) hd' (range (m + 1)) (fun k => -(k : ℤ))
        have e : ∏ k ∈ range (m + 1), (1 + (-(k : ℤ)) * -R) =
            ∏ k ∈ range (m + 1), (1 + (k : ℤ) * R) := prod_congr rfl (fun k _ => by ring)
        rwa [e] at this
      have v1 := val_congr K _ _ nz1 nz4 c1 l1
      have v2 := val_congr K _ _ nz2 nz3 c2 l2
      refine ⟨by rw [v1, v2, ht], by rw [v2, ← ht]; exact hval⟩
  · rw [if_neg ht] at he; omega

include hp h4 in
/-- Pair lemma in integer form — PROVED. -/
theorem tie_pair_dvd (h E n : ℕ) (hh : 1 ≤ h) (hE : 1 ≤ E)
    (h1 : E ≤ excess hp h4 n) (h2 : E ≤ excess hp h4 (n + h)) :
    (p : ℤ) ^ E ∣ gapPoly hp h4 h E n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by have : p % 4 = 1 := h4; omega
  set M := 3 * (n + h) + 3 + E + 3 * n + 3 with hMdef
  obtain ⟨R, hRn⟩ := OMA.MollFactorial.exists_sq_add_one_dvd_prime_pow p hp h4 M
  have hR : (p : ℤ) ^ M ∣ R ^ 2 + 1 := by exact_mod_cast hRn
  obtain ⟨tie1, hv1⟩ := transfer hp h4 n M E hE (by omega) R hR h1
  obtain ⟨tie2, hv2⟩ := transfer hp h4 (n + h) M E hE (by omega) R hR h2
  set U := ∏ k ∈ range h, (1 + ((n + 1 + k : ℕ) : ℤ) * R) with hU
  set V := ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * R) with hV
  have sX := Pp_split R n h
  have sY := Pm_split R n h
  have nzX := Pp_ne_zero hp h4 (K := M) (by omega) R hRn n
  have nzY := Pm_ne_zero hp h4 (K := M) (by omega) R hRn n
  have nzY' := Pm_ne_zero hp h4 (K := M) (by omega) R hRn (n + h)
  have nzV : V ≠ 0 := by intro h0; rw [sY, ← hV, h0, mul_zero] at nzY'; exact nzY' rfl
  set A := padicValInt p (Pp R n) with hAdef
  set s := padicValInt p V with hsdef
  have hRn1 : ((p ^ (3 * n + 3) : ℕ) : ℤ) ∣ R ^ 2 + 1 := by
    have : (p : ℤ) ^ (3 * n + 3) ∣ R ^ 2 + 1 := (pow_dvd_pow _ (by omega)).trans hR
    exact_mod_cast this
  have hRn2 : ((p ^ (3 * (n + h) + 3) : ℕ) : ℤ) ∣ R ^ 2 + 1 := by
    have : (p : ℤ) ^ (3 * (n + h) + 3) ∣ R ^ 2 + 1 := (pow_dvd_pow _ (by omega)).trans hR
    exact_mod_cast this
  have lA := Pp_val_lt hp h4 n (3 * n + 3) le_rfl R hRn1
  have lA' := Pp_val_lt hp h4 (n + h) (3 * (n + h) + 3) le_rfl R hRn2
  -- 2 R a ≡ P₊ - P₋  (mod p^M)
  have cmp : ∀ m, (p : ℤ) ^ M ∣ 2 * R * a m - (Pp R m - Pm R m) := by
    intro m
    have := OMA.MollFactorial.two_mul_r_mul_a_sub_split_dvd m p M R hRn
    simpa [Pp, Pm] using this
  have dvdXY : ∀ m B, B ≤ M → B ≤ padicValInt p (a m) → (p : ℤ) ^ B ∣ Pp R m - Pm R m := by
    intro m B hBM hBa
    have ha : (p : ℤ) ^ B ∣ 2 * R * a m :=
      dvd_mul_of_dvd_right ((pow_dvd_pow _ hBa).trans (padicValInt_dvd _)) _
    have := dvd_sub ha ((pow_dvd_pow _ hBM).trans (cmp m))
    simpa using this
  have h1' : (p : ℤ) ^ (A + E) ∣ Pp R n - Pm R n := dvdXY n (A + E) (by omega) hv1
  have hA' : padicValInt p (Pp R (n + h)) = A + s := by
    rw [tie2, sY, ← hV, padicValInt.mul nzY nzV, ← tie1]
  have h2' : (p : ℤ) ^ (A + s + E) ∣ Pp R n * U - Pm R n * V := by
    have := dvdXY (n + h) (A + s + E) (by omega) (by rw [← hA']; exact hv2)
    rwa [sX, sY, ← hU, ← hV] at this
  have hUV : (p : ℤ) ^ (s + E) ∣ U - V :=
    pair_int A s E _ _ U V nzX rfl h1' h2' (padicValInt_dvd V)
  have hUV' : (p : ℤ) ^ E ∣ U - V := (pow_dvd_pow _ (by omega)).trans hUV
  -- compare R with rt E
  set rE := rt hp h4 E with hrE
  have hrEs : (p : ℤ) ^ E ∣ rE ^ 2 + 1 := by exact_mod_cast rt_spec hp h4 E
  have hRE : (p : ℤ) ^ E ∣ R ^ 2 + 1 := (pow_dvd_pow _ (by omega)).trans hR
  have gdef : gapPoly hp h4 h E n = (∏ k ∈ range h, (1 + ((n + 1 + k : ℕ) : ℤ) * rE)) -
      ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * rE) := rfl
  have negform : ∀ r : ℤ, ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * r) =
      ∏ k ∈ range h, (1 + (-((n + 1 + k : ℕ) : ℤ)) * r) :=
    fun r => prod_congr rfl (fun k _ => by ring)
  rw [gdef]
  set c : ℕ → ℤ := fun k => ((n + 1 + k : ℕ) : ℤ) with hc
  set Ur := ∏ k ∈ range h, (1 + ((n + 1 + k : ℕ) : ℤ) * rE) with hUr
  set Vr := ∏ k ∈ range h, (1 - ((n + 1 + k : ℕ) : ℤ) * rE) with hVr
  rcases sqrt_pm hp2 E R rE hRE hrEs with hd | hd
  · have cU : (p : ℤ) ^ E ∣ U - Ur := prod_congr_root E R rE hd (range h) c
    have cV : (p : ℤ) ^ E ∣ V - Vr := by
      rw [hV, hVr, negform, negform]; exact prod_congr_root E R rE hd (range h) (fun k => -c k)
    have key : Ur - Vr = (U - V) - (U - Ur) + (V - Vr) := by ring
    rw [key]; exact dvd_add (dvd_sub hUV' cU) cV
  · have hd' : (p : ℤ) ^ E ∣ R - (-rE) := by simpa using hd
    have cU : (p : ℤ) ^ E ∣ U - Vr := by
      have := prod_congr_root E R (-rE) hd' (range h) c
      have e : ∏ k ∈ range h, (1 + c k * -rE) = Vr := by
        rw [hVr]; exact prod_congr rfl (fun k _ => by simp only [hc]; ring)
      rwa [e] at this
    have cV : (p : ℤ) ^ E ∣ V - Ur := by
      have := prod_congr_root E R (-rE) hd' (range h) (fun k => -c k)
      have e1 : ∏ k ∈ range h, (1 + -c k * R) = V := by
        rw [hV]; exact prod_congr rfl (fun k _ => by simp only [hc]; ring)
      have e2 : ∏ k ∈ range h, (1 + -c k * -rE) = Ur := by
        rw [hUr]; exact prod_congr rfl (fun k _ => by simp only [hc]; ring)
      rwa [e1, e2] at this
    have key : Ur - Vr = -((U - V) - (U - Vr) + (V - Ur)) := by ring
    rw [key]; exact dvd_neg.mpr (dvd_add (dvd_sub hUV' cU) cV)
/-- Number of residues `x < p^E` at which the gap polynomial is divisible by `p^E`. -/
noncomputable def rootCount (h E : ℕ) : ℕ :=
  ((range (p ^ E)).filter (fun x => (p : ℤ) ^ E ∣ gapPoly hp h4 h E x)).card

/-- Modulo `p^E`, `gapPoly ≡ 2 r B_h(x)` with `r` a unit, so roots of `gapPoly` are roots of `B_h`. -/
theorem gap_dvd_B (h E x : ℕ) (hE : 1 ≤ E)
    (hx : (p : ℤ) ^ E ∣ gapPoly hp h4 h E x) : (p : ℤ) ^ E ∣ (AB h).2.eval (x : ℤ) := by
  set r := rt hp h4 E with hrdef
  have hr : (p : ℤ) ^ E ∣ r ^ 2 + 1 := by have := rt_spec hp h4 E; exact_mod_cast this
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := RingHom.ext_int _ _
  have d1 := ab_congr ((p : ℤ) ^ E) r (x : ℤ) hr h
  have d2 := ab_congr ((p : ℤ) ^ E) (-r) (x : ℤ) (by simpa using hr) h
  rw [hid] at d1 d2
  set A := (AB h).1.eval₂ (RingHom.id ℤ) (x : ℤ)
  set B := (AB h).2.eval₂ (RingHom.id ℤ) (x : ℤ)
  have eU : ∏ k ∈ range h, (1 + ((x : ℤ) + ((k + 1 : ℕ) : ℤ)) * r) =
      ∏ k ∈ range h, (1 + ((x + 1 + k : ℕ) : ℤ) * r) :=
    prod_congr rfl (fun k _ => by push_cast; ring)
  have eV : ∏ k ∈ range h, (1 + ((x : ℤ) + ((k + 1 : ℕ) : ℤ)) * -r) =
      ∏ k ∈ range h, (1 - ((x + 1 + k : ℕ) : ℤ) * r) :=
    prod_congr rfl (fun k _ => by push_cast; ring)
  rw [eU] at d1; rw [eV] at d2
  unfold gapPoly at hx; simp only at hx
  rw [← hrdef] at hx
  have h2rB : (p : ℤ) ^ E ∣ B * (2 * r) := by
    have := dvd_add (dvd_sub d1 d2) hx
    have e : B * (2 * r) = (A + r * B - ∏ k ∈ range h, (1 + ((x + 1 + k : ℕ) : ℤ) * r)) -
        (A + -r * B - ∏ k ∈ range h, (1 - ((x + 1 + k : ℕ) : ℤ) * r)) +
        ((∏ k ∈ range h, (1 + ((x + 1 + k : ℕ) : ℤ) * r)) -
          ∏ k ∈ range h, (1 - ((x + 1 + k : ℕ) : ℤ) * r)) := by ring
    rw [e]; exact this
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp5 : (5 : ℤ) ≤ p := by
    have := hp.two_le
    have : p ≠ 2 := by rintro rfl; norm_num at h4
    have : p ≠ 3 := by rintro rfl; norm_num at h4
    have : p ≠ 4 := by rintro rfl; norm_num at h4
    omega
  have hnd : ¬ (p : ℤ) ∣ 2 * r := by
    intro hd
    rcases hpZ.dvd_or_dvd hd with hd | hd
    · have := Int.le_of_dvd (by norm_num) hd; omega
    · have h1 : (p : ℤ) ∣ r ^ 2 + 1 := (dvd_pow_self _ (by omega)).trans hr
      have h2 : (p : ℤ) ∣ r ^ 2 := dvd_pow hd (by norm_num)
      have h3 := (Int.dvd_add_right h2).1 h1
      have := Int.le_of_dvd (by norm_num) h3; omega
  have hcop : IsCoprime ((p : ℤ) ^ E) (2 * r) :=
    (hpZ.irreducible.coprime_iff_not_dvd.2 hnd).pow_left
  exact hcop.dvd_of_dvd_mul_right h2rB

include hp h4 in
/-- Root-count bound (PROVED): reduce to the fixed nonzero polynomial `B_h = Im ∏ (1+(X+k+1) i)`
and apply `poly_root_density`. -/
theorem rootCount_small (h : ℕ) (hh : 1 ≤ h) :
    ∀ δ : ℝ, 0 < δ → ∃ E0 : ℕ, ∀ E ≥ E0, (rootCount hp h4 h E : ℝ) ≤ δ * (p ^ E : ℕ) := by
  intro δ hδ
  obtain ⟨E0, hE0⟩ := poly_root_density hp _ (AB h).2 (B_ne_zero h hh) le_rfl δ hδ
  refine ⟨max E0 1, fun E hE => le_trans ?_ (hE0 E (le_trans (le_max_left _ _) hE))⟩
  have hE1 : 1 ≤ E := le_trans (le_max_right _ _) hE
  unfold rootCount rc
  exact_mod_cast card_le_card (fun x hx => by
    simp only [mem_filter] at hx ⊢
    exact ⟨hx.1, gap_dvd_B hp h4 h E x hE1 hx.2⟩)

/-- Generic periodic counting. -/
theorem periodic_count (f : ℕ → Prop) [DecidablePred f] (m : ℕ) (hm : 0 < m)
    (hf : ∀ n, f n → f (n % m)) (N : ℕ) :
    ((range N).filter f).card ≤ (N / m + 1) * ((range m).filter f).card := by
  classical
  have hinj : Set.InjOn (fun n => (n / m, n % m)) (((range N).filter f : Finset ℕ) : Set ℕ) := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    have e1 := Nat.div_add_mod x m
    have e2 := Nat.div_add_mod y m
    rw [hxy.1, hxy.2] at e1; omega
  calc ((range N).filter f).card
      = (((range N).filter f).image (fun n => (n / m, n % m))).card :=
        (card_image_of_injOn hinj).symm
    _ ≤ (range (N / m + 1) ×ˢ (range m).filter f).card := by
        apply card_le_card
        intro z hz
        rw [mem_image] at hz
        obtain ⟨n, hn, rfl⟩ := hz
        simp only [mem_filter, mem_range] at hn
        simp only [mem_product, mem_range, mem_filter]
        refine ⟨?_, Nat.mod_lt _ hm, hf n hn.2⟩
        have : n / m ≤ N / m := Nat.div_le_div_right hn.1.le
        omega
    _ = (N / m + 1) * ((range m).filter f).card := by rw [card_product, card_range]

theorem prod_congr_fun (q : ℤ) (f g : ℕ → ℤ) (hfg : ∀ k, q ∣ f k - g k) (h : ℕ) :
    q ∣ (∏ k ∈ range h, f k) - ∏ k ∈ range h, g k := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [prod_range_succ, prod_range_succ]
    have e : (∏ k ∈ range h, f k) * f h - (∏ k ∈ range h, g k) * g h =
        ((∏ k ∈ range h, f k) - ∏ k ∈ range h, g k) * f h + (∏ k ∈ range h, g k) * (f h - g h) := by
      ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right (hfg h) _)

include hp h4 in
theorem gapPoly_mod (h E n : ℕ) :
    (p : ℤ) ^ E ∣ gapPoly hp h4 h E n - gapPoly hp h4 h E (n % p ^ E) := by
  have hx : ∀ k : ℕ, (p : ℤ) ^ E ∣ ((n + 1 + k : ℕ) : ℤ) - ((n % p ^ E + 1 + k : ℕ) : ℤ) := by
    intro k
    have : ((n + 1 + k : ℕ) : ℤ) - ((n % p ^ E + 1 + k : ℕ) : ℤ) = ((p ^ E * (n / p ^ E) : ℕ) : ℤ) := by
      have hn : n + 1 + k = (n % p ^ E + 1 + k) + p ^ E * (n / p ^ E) := by
        have := Nat.div_add_mod n (p ^ E); omega
      rw [hn]; push_cast; ring
    rw [this]; push_cast; exact dvd_mul_right _ _
  unfold gapPoly
  simp only
  have e : ∀ a b c d : ℤ, (a - b) - (c - d) = (a - c) - (b - d) := by intros; ring
  rw [e]
  apply dvd_sub
  · exact prod_congr_fun _ _ _ (fun k => by
      have e2 : (1 + ((n + 1 + k : ℕ) : ℤ) * rt hp h4 E) - (1 + ((n % p ^ E + 1 + k : ℕ) : ℤ) * rt hp h4 E)
          = (((n + 1 + k : ℕ) : ℤ) - ((n % p ^ E + 1 + k : ℕ) : ℤ)) * rt hp h4 E := by ring
      rw [e2]; exact dvd_mul_of_dvd_left (hx k) _) h
  · exact prod_congr_fun _ _ _ (fun k => by
      have e2 : (1 - ((n + 1 + k : ℕ) : ℤ) * rt hp h4 E) - (1 - ((n % p ^ E + 1 + k : ℕ) : ℤ) * rt hp h4 E)
          = -((((n + 1 + k : ℕ) : ℤ) - ((n % p ^ E + 1 + k : ℕ) : ℤ)) * rt hp h4 E) := by ring
      rw [e2]; exact dvd_neg.mpr (dvd_mul_of_dvd_left (hx k) _)) h

include hp h4 in
/-- For each fixed gap `h`, divisibility of the gap polynomial has density → 0
(PROVED from `rootCount_small` + periodicity). -/
theorem gap_poly_density (h : ℕ) (hh : 1 ≤ h) :
    ∀ δ : ℝ, 0 < δ → ∃ E0 : ℕ, ∀ E ≥ E0, ∀ᶠ N in atTop,
      (((range N).filter (fun n => (p : ℤ) ^ E ∣ gapPoly hp h4 h E n)).card : ℝ) ≤ δ * N := by
  intro δ hδ
  obtain ⟨E0, hE0⟩ := rootCount_small hp h4 h hh (δ / 2) (by positivity)
  refine ⟨E0, fun E hE => ?_⟩
  have hpE : 0 < p ^ E := pow_pos hp.pos E
  filter_upwards [eventually_ge_atTop (p ^ E)] with N hN
  have hc := periodic_count (fun n => (p : ℤ) ^ E ∣ gapPoly hp h4 h E n) (p ^ E) hpE
    (fun n hn => by
      have := gapPoly_mod hp h4 h E n
      have := dvd_sub hn this
      simpa using this) N
  have hR := hE0 E hE
  have hcR : (((range N).filter (fun n => (p : ℤ) ^ E ∣ gapPoly hp h4 h E n)).card : ℝ) ≤
      ((N / p ^ E + 1 : ℕ) : ℝ) * (rootCount hp h4 h E : ℝ) := by
    unfold rootCount; exact_mod_cast hc
  have hq : ((N / p ^ E : ℕ) : ℝ) * (p ^ E : ℕ) ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (p ^ E)
  have hN' : ((p ^ E : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ (rootCount hp h4 h E : ℝ) := by positivity
  calc _ ≤ ((N / p ^ E + 1 : ℕ) : ℝ) * (rootCount hp h4 h E : ℝ) := hcR
    _ ≤ ((N / p ^ E + 1 : ℕ) : ℝ) * (δ / 2 * (p ^ E : ℕ)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = δ / 2 * (((N / p ^ E : ℕ) : ℝ) * (p ^ E : ℕ)) + δ / 2 * (p ^ E : ℕ) := by push_cast; ring
    _ ≤ δ / 2 * N + δ / 2 * N := by gcongr
    _ = δ * N := by ring

include hp h4 in
/-- `excess_exists` follows from the three statements above (this glue is fully proved). -/
theorem excess_exists' :
    ∃ e : ℕ → ℕ,
      (∀ η : ℝ, 0 < η → ∃ n0 : ℕ, ∀ n ≥ n0,
        ((p : ℝ) - 1) * (padicValInt p (a n) : ℝ) ≤ (1 + η) * n + ((p : ℝ) - 1) * e n) ∧
      (∀ h : ℕ, 1 ≤ h → ∀ δ : ℝ, 0 < δ → ∃ E0 : ℕ, ∀ E ≥ E0,
        ∀ᶠ N in atTop, (pairCnt e E h N : ℝ) ≤ δ * N) := by
  refine ⟨excess hp h4, excess_upper_bound hp h4, ?_⟩
  intro h hh δ hδ
  obtain ⟨E0, hE0⟩ := gap_poly_density hp h4 h hh δ hδ
  refine ⟨max E0 1, fun E hE => ?_⟩
  filter_upwards [hE0 E (le_trans (le_max_left _ _) hE)] with N hN
  refine le_trans ?_ hN
  unfold pairCnt
  exact_mod_cast card_le_card (by
    intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨hn.1, tie_pair_dvd hp h4 h E n hh (le_trans (le_max_right _ _) hE) hn.2.1 hn.2.2⟩)

end A105751Density
