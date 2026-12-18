import Tidal.Fluctuation.Pair

open Set Filter Topology Real
namespace Tidal.Fluctuation
noncomputable section
open BianchiIX MeasureTheory Mixing
open scoped ENNReal Classical

open Deviation (Pair area invariant)
variable {n : ℕ} {s t : ℝ} {g : Pair → ℝ}

def centered (t : ℝ) (g : Pair → ℝ) (p : Pair) :=
  exp (t*(g p-∫ q, g q ∂invariant))

theorem centered_eq (t : ℝ) (g : Pair → ℝ) :
    centered t g = fun p => exp (|t|-t*(∫ q, g q ∂invariant)) * laplace t g p := by
  funext p
  rw [centered,laplace,← exp_add]
  congr 1
  ring

theorem Sensitive.centered_int (h : Sensitive n s g) (t : ℝ) :
    Integrable (centered t g) invariant := by
  rw [centered_eq]
  exact (h.tilt_int _).const_mul _

theorem Sensitive.centered_bound (h : Sensitive n s g) (hs : 0 ≤ s) (ht : |t| *(10*s) ≤ 1) :
    (∫ p, centered t g p ∂invariant) ≤ exp (2*(n*(|t| *(10*s))^2+1)) := by
  rw [centered_eq,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.moment hs ht) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

def deviates (g : Pair → ℝ) (δ : ℝ) :=
  {p | δ ≤ |g p-∫ q, g q ∂invariant|}

theorem Sensitive.markov (h : Sensitive n s g) (hs : 0 ≤ s) (ht : |t| *(10*s) ≤ 1)
    (hp : 0 ≤ t) (δ : ℝ) :
    area.real (deviates g δ) ≤ 8*exp (2*(n*(|t| *(10*s))^2+1)-t*δ) := by
  let u := fun p => centered t g p+centered (-t) g p
  have hm : deviates g δ ⊆ {p | exp (t*δ) ≤ u p} := by
    intro p he
    apply le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hp))
    unfold u centered
    rcases le_total 0 (g p-∫ q, g q ∂invariant) with ha|ha
    · rw [abs_of_nonneg ha]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos ha,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hi := (h.centered_int t).add (h.centered_int (-t))
  have ha := mul_meas_ge_le_integral_of_nonneg
    (f := u) (.of_forall fun _ => add_nonneg (exp_pos _).le (exp_pos _).le) hi (exp (t*δ))
  have hv := (mul_le_mul_of_nonneg_left (measureReal_mono hm) (exp_pos _).le).trans ha
  unfold u at hv
  rw [integral_add (h.centered_int _) (h.centered_int _)] at hv
  have hn : |(-t)| *(10*s) ≤ 1 := by rwa [abs_neg]
  have hb := hv.trans (add_le_add (h.centered_bound hs ht) (h.centered_bound hs hn))
  rw [abs_neg] at hb
  refine (Recurrence.compare_area _).1.trans ?_
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [hb]

/-- Uniform in the choice of score, including extrema over
alignments. No independence of successive bits is required. -/
theorem concentration {δ : ℝ} (hd : 0 < δ) (hn : 0 < n) (h : Sensitive n (1/n) g) :
    area.real (deviates g δ) ≤ 8*exp (2-(min δ 1)^2*n/800) := by
  let a := min δ 1
  let t := a*n/400
  have ha : 0 < a := lt_min hd one_pos
  have ht : 0 ≤ t := by unfold t; positivity
  have he : |t| *(10*(1/(n:ℝ))) = a/40 := by
    rw [abs_of_nonneg ht]
    unfold t
    field_simp
    ring
  refine (h.markov (by positivity) (show |t| *(10*(1/(n:ℝ))) ≤ 1 by
    rw [he]; linarith only [show a ≤ 1 from min_le_right ..]) ht δ).trans ?_
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  change _ ≤ 2-a^2*n/800
  have hh := mul_le_mul_of_nonneg_left (show a ≤ δ from min_le_left ..) ht
  unfold t at *
  linarith only [hh]

theorem exponential {δ : ℝ} (hd : 0 < δ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∀ g : Pair → ℝ, Sensitive n (1/n) g →
      area (deviates g δ) ≤ ENNReal.ofReal (exp (-c*n)) := by
  let c := (min δ 1)^2/1600
  have hp : 0 < c := by unfold c; positivity
  refine ⟨c,hp,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((log 8+2)/c))] with n hn he g h
  rw [div_le_iff₀ hp] at he
  have hb := concentration hd hn h
  have hh : 8*exp (2-(min δ 1)^2*n/800) ≤ exp (-c*n) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 8),← exp_add,exp_le_exp]
    unfold c at *
    linarith only [he]
  rw [← ofReal_measureReal (μ := area) (s := deviates g δ)]
  exact ENNReal.ofReal_le_ofReal (hb.trans hh)

end
end Tidal.Fluctuation
