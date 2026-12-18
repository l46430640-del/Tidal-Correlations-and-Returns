import Tidal.AreaWave.Constraint
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! Energy and adjusted energy in logarithmic area time.
The two integrals have the same spatial divergence. -/

open MeasureTheory

theorem parameter {F G : Scalar} {s c d : ℝ} {U : Set ℝ} (ho : IsOpen U) (hs : s ∈ U)
    (hf : ∀ t ∈ U, Continuous (fun x => F (t,x)))
    (hg : ∀ p : Point, p.1 ∈ U → ContinuousAt G p)
    (hd : ∀ p : Point, p.1 ∈ U → HasDerivAt (fun r => F (r,p.2)) (G p) p.1) :
    HasDerivAt (fun r => ∫ x in c..d, F (r,x)) (∫ x in c..d, G (s,x)) s := by
  obtain ⟨ε,hε,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hs)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall s ε).prod (isCompact_uIcc (a := c) (b := d))).exists_bound_of_continuousOn
    (show ContinuousOn G _ from
      fun p hp => (hg p (he hp.1)).continuousWithinAt)
  have hcg : Continuous (fun x => G (s,x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hg (s,x) hs).comp (f := fun y => (s,y)) (by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => F (u,x)) (F' := fun u x => G (u,x)) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds s hε) ?_ ((hf s hs).intervalIntegrable _ _)
    hcg.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · exact (eventually_mem_set.mpr (ho.mem_nhds hs)).mono fun u hu =>
      (hf u hu).aestronglyMeasurable
  · exact Eventually.of_forall fun x hx u hu => hC (u,x) ⟨hu,uIoc_subset_uIcc hx⟩
  exact Eventually.of_forall fun x _ u hu => hd (u,x) (he hu)

def wave (v : Sheet) (p : Point) := E v p/a v p
def total (v : Sheet) (p : Point) := (E v p+2*d v p)/a v p
def gain (v : Sheet) (p : Point) := (d v p*E v p+cross v p)/a v p
def drift (v : Sheet) (p : Point) := (cross v p+6*d v p)/a v p
def mean (g : Scalar) (t : ℝ) := ∫ x in (0:ℝ)..1, g (t,x)

theorem wave_nonneg (v : Sheet) (p : Point) : 0 ≤ wave v p :=
  div_nonneg (E_nonneg _ _) (a_pos _ _).le

theorem wave_total (v : Sheet) (p : Point) : wave v p ≤ total v p :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_right (by have := d_pos v p; positivity))
    (a_pos ..).le

theorem price (v : Sheet) (p : Point) : |drift v p| ≤ 3*total v p := by
  rw [drift,total,abs_div,abs_of_pos (a_pos v p),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (a_pos ..).le
  rw [abs_le]
  have h := abs_le.mp (cross_le v p)
  constructor <;> linarith [h.1,h.2,E_nonneg v p,d_pos v p]

theorem revenue (v : Sheet) (p : Point) :
    d v p*wave v p ≤ wave v p + gain v p := by
  simp only [wave,gain,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (a_pos ..).le
  linarith [(abs_le.mp (cross_le v p)).1]

theorem integral (g : Scalar) (t : ℝ) (hc : ∀ x, ContinuousAt g (t,x)) :
    Continuous (fun x => g (t,x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hc x).comp (f := fun r => (t,r)) (by fun_prop)

theorem mean_compare {F G : Scalar} {t : ℝ}
    (hf : Continuous (fun x => F (t,x))) (hg : Continuous (fun x => G (t,x)))
    (he : ∀ x, F (t,x) ≤ G (t,x)) :
    mean F t ≤ mean G t :=
  intervalIntegral.integral_mono_on zero_le_one (hf.intervalIntegrable ..)
    (hg.intervalIntegrable ..) fun x _ => he x

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}


namespace Slab
variable (h : Slab f U v) (hp : p.1 ∈ U)
include h hp

theorem sm_wave : ContDiffAt ℝ ∞ (wave v) p :=
  (h.sm_E hp).div (h.sm_a hp) (a_pos ..).ne'

theorem sm_total : ContDiffAt ℝ ∞ (total v) p :=
  ((h.sm_E hp).add (contDiffAt_const.mul (h.sm_d hp))).div (h.sm_a hp) (a_pos ..).ne'

theorem sm_gain : ContDiffAt ℝ ∞ (gain v) p :=
  (((h.sm_d hp).mul (h.sm_E hp)).add (h.sm_cross hp)).div (h.sm_a hp) (a_pos ..).ne'

theorem sm_drift : ContDiffAt ℝ ∞ (drift v) p :=
  ((h.sm_cross hp).add (contDiffAt_const.mul (h.sm_d hp))).div (h.sm_a hp) (a_pos ..).ne'

theorem Twave : Along p T (wave v) (2*ang (J v) p+gain v p) := by
  apply ((h.TE hp).div (h.Ta hp) (a_pos ..).ne').eq
  unfold gain
  have := a_pos v p
  field_simp
  ring

theorem Ttotal : Along p T (total v) (2*ang (J v) p+drift v p) := by
  apply (((h.TE hp).add ((h.Td hp).scale 2)).div (h.Ta hp) (a_pos ..).ne').eq
  unfold drift
  have := a_pos v p
  field_simp
  ring

omit hp
variable (ht : t ∈ U)
include ht

theorem derivative {F G : Scalar} (hf : ∀ {p : Point}, p.1 ∈ U → ContDiffAt ℝ ∞ F p)
    (hg : ∀ {p : Point}, p.1 ∈ U → ContDiffAt ℝ ∞ G p)
    (hd : ∀ {p : Point}, p.1 ∈ U → Along p T F (2*ang (J v) p+G p)) :
    HasDerivAt (mean F) (mean G t) t := by
  have hc : Continuous (fun x => ang (J v) (t,x)) :=
    integral _ _ fun _ => (second (h.sm_J ht) X).continuousAt
  have he : ∫ x in (0:ℝ)..1, ang (J v) (t,x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => J v (t,x))
      (fun x _ => angular ((h.sm_J (p := (t,x)) ht).differentiableAt (by simp)))
      (hc.intervalIntegrable ..)]
    have hh : v (t,1) = v (t,0) := by simpa [March.slice] using h.period ht 0
    simp [J,w,y,u,z,hh]
  have ha : Continuous (fun x => G (t,x)) := integral _ _ fun _ => (hg ht).continuousAt
  apply (parameter (F := F) (G := fun p => 2*ang (J v) p+G p)
    h.region ht (c := 0) (d := 1) (fun s hs => integral F s fun _ => (hf hs).continuousAt)
    (fun _ hs => (continuousAt_const.mul (second (h.sm_J hs) X).continuousAt).add
      (hg hs).continuousAt) (fun _ hs => at_time (hf hs) (hd hs))).congr_deriv
  rw [intervalIntegral.integral_add (f := fun x => 2*ang (J v) (t,x))
    ((continuous_const.mul hc).intervalIntegrable ..)
    (ha.intervalIntegrable ..),intervalIntegral.integral_const_mul,he,mul_zero,zero_add]
  rfl

theorem basic : HasDerivAt (mean (wave v)) (mean (gain v) t) t :=
  h.derivative ht (fun hq => h.sm_wave hq) (fun hq => h.sm_gain hq) (fun hq => h.Twave hq)

theorem adjusted : HasDerivAt (mean (total v)) (mean (drift v) t) t :=
  h.derivative ht (fun hq => h.sm_total hq) (fun hq => h.sm_drift hq) (fun hq => h.Ttotal hq)

end Slab

end
end Tidal.AreaWave
