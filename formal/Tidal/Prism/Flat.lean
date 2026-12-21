import Tidal.Prism.Resolution
import Tidal.Pulse.Epoch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

variable {C K : ℝ}

theorem spread (h : Controlled a C) (i : ℕ) : a.T i/8 ≤ width a (i+1) := by
  have hs := (h.late.speed i).trans
    (mul_le_mul_of_nonneg_left (h.late.sizes i).2.2.1.le (a.vpos i).le)
  have hx : exp (a.T i/2) ≤ a.v i / exp (-a.T i) := by
    rw [exp_neg,div_inv_eq_mul,show exp (a.T i) = exp (a.T i/2)*exp (a.T i/2) by
      rw [← exp_add]; congr 1; ring]
    linarith only [mul_le_mul_of_nonneg_right hs (exp_pos (a.T i/2)).le]
  have hd : exp (a.T i/2)^2 ≤ a.d i := by
    rw [a.d_eq]
    exact pow_le_pow_left₀ (exp_pos _).le hx 2
  have hl := log_le_log (by positivity) hd
  rw [log_pow,log_exp] at hl
  rw [Surge.width,Surge.depth,Nat.add_sub_cancel]
  push_cast at hl
  linarith

theorem model_gap (a : Train) (i : ℕ) :
    1-1/ratio a i = (1-a.r i)^2/(1+a.r i^2) := by
  rw [(Prism.normal_form (one a i)).1,parameter_eq,Passage.Q]
  have hr := (a.observed i).1
  field_simp
  ring

theorem threshold (e : Estimate a i x) (s : Side) :
    (1-a.r i)^2 ≤ 2*(Prism.gap s x + 30*err a i) := by
  have hx := (Panorama.range e.large).1
  have hu : 1-1/ratio a i ≤ Prism.gap s x+30*err a i := by
    cases s <;> simp only [Prism.gap,Side.sign] <;> linarith only [(abs_le.mp e.reciprocal).2,hx]
  rw [model_gap,div_le_iff₀ (by positivity)] at hu
  have hh := Prism.gap_pos e.large s
  have he := err_pos a i
  obtain ⟨hl,hr⟩ := a.observed i
  exact hu.trans (by rw [mul_comm]; gcongr; nlinarith)

theorem clearance (h : Controlled a C) (e : Estimate a (i+1) x) (s : Side) :
    1 ≤ 2*(Prism.gap s x+30*err a (i+1))*a.T i^6 := by
  obtain ⟨ht,hc,hb,_⟩ := h.late.sizes i
  have ht' := h.late.time_upper i ht hc (a.tall (by linarith) (h.late.speed i) hb).1
  have hh := (h.late.gap (i+1)).trans (mul_le_mul_of_nonneg_left ht'
    (sub_nonneg.mpr (a.observed _).2.le))
  have hk := one_le_pow₀ (n := 2) hh
  rw [mul_pow,← pow_mul] at hk
  exact hk.trans (mul_le_mul_of_nonneg_right (threshold e s) (by positivity : 0 ≤ a.T i^6))

theorem noise_pos (a : Train) (i : ℕ) (hδ : 0 < δ) : 0 < Panorama.tolerance a i δ := by
  unfold Panorama.tolerance Surge.small Passage.lip
  positivity

theorem decay (h : Controlled a C) (hδ : 0 < δ) (hK : 0 ≤ K) :
    ∀ᶠ i in atTop, 2*(K*Panorama.tolerance a (i+1) δ+30*err a (i+1))*a.T i^6 < 1 := by
  let f := 67+4/δ
  have hf : 0 < f := by unfold f; positivity
  filter_upwards [a.diverges.eventually
    (Shadow.dominates (by norm_num : (0:ℝ) < 1/8) 6 (2*(K*f+30)))] with i hh
  have ht := (h.late.sizes i).1
  have hw := spread h i
  have hu : Surge.small a (i+1) ≤ exp (-(a.T i/8)) := exp_le_exp.mpr (by linarith)
  have he : err a (i+1) ≤ exp (-(a.T i/8)) := by
    rw [err,Surge.small,sq,← exp_add,exp_le_exp]; linarith
  have hm : Panorama.tolerance a (i+1) δ ≤ f * exp (-(a.T i/8)) := by
    have hx : exp (-Surge.width a (i+1)) ≤ exp (-(a.T i/8)) := exp_le_exp.mpr (by linarith)
    rw [Panorama.tolerance,Passage.lip,show f * exp (-(a.T i/8)) =
      67*exp (-(a.T i/8))+2*(2*exp (-(a.T i/8))/δ) by unfold f; ring]
    gcongr
  calc
    _ ≤ 2*(K*(f*exp (-(a.T i/8)))+30*exp (-(a.T i/8)))*a.T i^6 := by gcongr
    _ = 2*(K*f+30)*a.T i^6 / exp (1/8*a.T i) := by rw [exp_neg,show 1/8*a.T i = a.T i/8 by ring]; ring
    _ < _ := (div_lt_one (exp_pos _)).mpr hh

end
end Tidal.Prism
