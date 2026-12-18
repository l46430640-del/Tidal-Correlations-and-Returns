import Tidal.Plateau.Loss
import Tidal.Plateau.Clocks

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt
open Cost Optics
open scoped Matrix.Norms.Frobenius

def phase (N : Mat) := spread (special N)-1

theorem response {M N : Mat} (hp : Guard.Protects M) (hl : 1 < ‖special M‖)
    {T H : ℝ} (hd : exp (2*T-2*H) ≤ clearance M) (hh : log 10 ≤ H)
    (hn : weight (M-N) ≤ exp (2*T-10*H)) :
    weight (M-N) ≤ (1/2)*clearance M ∧ 1/2 ≤ ‖special N‖ ∧
    ‖special N-special M‖ ≤ weight (M-N)*exp (3*H-2*T)*‖special M‖ := by
  let E := weight (M-N)
  let u := E*exp (3*H-2*T)
  have hE : 0 ≤ E := sqrt_nonneg _
  have hu : 0 ≤ u := mul_nonneg hE (exp_pos _).le
  have hh' := (log_pos (by norm_num : (1:ℝ)<10)).trans_le hh
  have hx : u ≤ 1/100 := by
    apply (mul_le_mul_of_nonneg_right hn (exp_pos (3*H-2*T)).le).trans
    rw [← exp_add,show (1:ℝ)/100 = exp (-(log 10+log 10)) by
      rw [exp_neg,exp_add,exp_log (by norm_num : (0:ℝ)<10)]; norm_num,exp_le_exp]
    linarith only [hh,hh']
  have hg : E ≤ (u/10)*clearance M := by
    have hd' := (exp_pos _).trans_le hd
    have he := (le_log_iff_exp_le hd').mpr hd
    have he' : 10 ≤ exp (3*H-2*T)*clearance M := by
      rw [← exp_log (by norm_num : (0:ℝ)<10),← exp_log hd',← exp_add,exp_le_exp]
      linarith only [hh,he]
    unfold u
    linarith only [mul_le_mul_of_nonneg_left he' hE]
  have ht := (hp _ hu hx _ (show Guard.Accept M N u by
    rw [Guard.Accept,mul_assoc]
    exact hg)).2
  refine ⟨hg.trans (mul_le_mul_of_nonneg_right (by linarith only [hx])
    ((exp_pos _).le.trans hd)),?_,ht⟩
  have ha := norm_sub_norm_le (special M) (special N)
  rw [norm_sub_rev] at ha
  linarith only [hl,ha,ht,mul_le_mul_of_nonneg_right hx (norm_nonneg (special M))]

theorem safe {M N : Mat} (hp : Guard.Protects M) (hl : 1 < ‖special M‖)
    {T Z H : ℝ} (hc : Resolves M T Z H) (hh : log 10 ≤ H)
    (hn : weight (M-N) ≤ exp (2*T-10*H)) :
    Resolves N T Z (10*H) ∧ 1/2 ≤ ‖special N‖ ∧
      ‖special N-special M‖ ≤ weight (M-N)*exp (3*H-2*T)*‖special M‖ := by
  have he := hc.clock
  rw [area,abs_le] at he
  have h₀ := hc.valid
  obtain ⟨hy,h₁,h₂⟩ := response hp hl (T := T) (H := H) ((le_log_iff_exp_le h₀).mp (by
    linarith only [he.1])) hh hn
  have hd := hc.noise (N := N) (show (1/2:ℝ) ∈ Ico 0 1 by norm_num) (by
    rw [Tidal.Precision.frobenius,norm_sub_rev,← Tidal.Precision.frobenius]
    exact hy)
  have hh' := (log_pos (by norm_num : (1:ℝ)<10)).trans_le hh
  have hk : H-2*log (1-1/2) ≤ 10*H := by
    rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv]
    linarith only [hh,hh',log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤10)]
  exact ⟨⟨hd.valid,hd.clock.trans hk,hd.field.trans hk⟩,h₁,h₂⟩

theorem convert_error {M N : Mat} {T H x : ℝ}
    (hu : 0 ≤ H) (hm : ‖special M‖ ≤ exp H)
    (h : ‖special N-special M‖ ≤ weight (M-N)*exp (3*H-2*T)*‖special M‖)
    (hr : |phase N-x| ≤ exp H*(exp (-2*T)+‖special N-special M‖)) :
    |phase N-x| ≤ exp (10*H-2*T)*(1+weight (M-N)) := by
  have he : 0 ≤ weight (M-N) := sqrt_nonneg _
  apply hr.trans
  rw [mul_add,mul_add,mul_one]
  refine add_le_add ?_ ?_
  · rw [← exp_add,exp_le_exp]; linarith only [hu]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hm
    (by positivity))) (exp_pos _).le).trans ?_
  rw [mul_assoc (Optics.weight _),← exp_add,mul_left_comm,mul_comm (Optics.weight _),← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [hu])) he

end Tilt

namespace Actual
open BianchiIX Tilt
variable {g : Weaver.Metric} (p : Actual g b) {c : ℝ} {a : ℂ}
include p

/-- In fixed units the linear error bound holds throughout the closed
interval, uniformly in the triad. The report need not be trace-free. -/
theorem instrument_error (hm : moving b.a.o c (b.θ 0) b.start) (ha : a ≠ 0) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ N : Mat, let E := Optics.weight (a • f.weyl g τ-N)
      E ≤ exp (2*b.area i-K*log (b.area i)) →
      Cost.Resolves N (b.area i) (log (b.a.o.φ (b.parameter τ))) (K*log (b.area i)) ∧
        |Tilt.phase N-gaussMap^[i] x| ≤ b.sharp i K*(1+E) := by
  obtain ⟨J,hJ,h⟩ := p.safe_band
  obtain ⟨L,hL,l⟩ := p.band_area hm
  obtain ⟨K,hK,k⟩ := p.stable_reading
  let R := J+L+K+|log ‖a‖|+log 10
  have hp := log_pos (by norm_num : (1:ℝ)<10)
  refine ⟨10*R,by unfold R; positivity,?_⟩
  filter_upwards [h,l,k,(tendsto_log_atTop.comp b.area_top).eventually
    (eventually_ge_atTop 1)] with i hi hl hk ht f τ hτ N E hN
  change 1 ≤ log (b.area i) at ht
  let H := R*log (b.area i)
  have hu : log 10 ≤ H ∧ J*log (b.area i) ≤ H ∧ L*log (b.area i)+|log ‖a‖| ≤ H ∧
      K*log (b.area i) ≤ H := by
    unfold H R
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [mul_le_mul_of_nonneg_left ht hp.le,
      mul_le_mul_of_nonneg_left ht (abs_nonneg (log ‖a‖)),abs_nonneg (log ‖a‖),hp,
      mul_pos hJ (one_pos.trans_le ht),mul_pos hL (one_pos.trans_le ht),mul_pos hK (one_pos.trans_le ht)]
  obtain ⟨h₁,h₂,h₃⟩ := hi f τ hτ
  have h₄ := (hl f τ hτ).2.scale ha
  have hr : Cost.Resolves (a • f.weyl g τ) (b.area i)
      (log (b.a.o.φ (b.parameter τ))) H :=
    ⟨h₄.valid,h₄.clock.trans hu.2.2.1,h₄.field.trans hu.2.2.1⟩
  have he : special (a • f.weyl g τ) = f.signal g τ := Tides.units ha _
  have he' := congrArg norm he
  rw [mul_assoc] at hN
  obtain ⟨hm',hs,hn⟩ := safe (h₃ a ha) (h₁.trans_eq he'.symm) hr hu.1 hN
  refine ⟨by rw [mul_assoc]; exact hm',?_⟩
  rw [Logbook.sharp,mul_assoc]
  apply convert_error (hp.le.trans hu.1) (he'.trans_le (h₂.trans (exp_le_exp.mpr hu.2.1))) hn
  rw [he]
  exact (hk f τ hτ _ hs).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr hu.2.2.2) (by positivity))

end Actual

end
end Tidal.Letter
