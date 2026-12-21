import Tidal.Ranging.Scale
import Tidal.Ranging.Radius

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

namespace Point
open Letter.Tilt Sharp
variable {p : Point C δ} {w : ℕ → Point C δ} {σ : ℕ → ℂ}

variable {z : ℂ}

def loss (p : Point C δ) (z : ℂ) := exp (-2*p.floor) + ‖z-p.value‖

theorem loss_pos (p : Point C δ) (z : ℂ) : 0 < loss p z := by unfold loss; positivity

theorem coarse (ht : 1 ≤ t) (hq : |p.shape| ≤ exp t)
    (hl : -log (p.loss z)-t < t) :
    weight z*|spread z-p.shape| ≤ exp (10*t)*p.loss z := by
  have he : 7+exp t ≤ exp (10*t)*p.loss z := by
    have hg : 8*exp t ≤ exp (10*t)*p.loss z := by
      apply (mul_le_mul_of_nonneg_right (show 8 ≤ exp 7 by linarith [add_one_le_exp 7])
        (exp_pos t).le).trans
      rw [← exp_log (loss_pos p z),← exp_add,← exp_add,exp_le_exp]
      linarith only [hl,ht]
    linarith only [hg,add_one_le_exp t,ht]
  have hw := weight_bounds z
  apply (mul_le_mul_of_nonneg_left (abs_sub ..) hw.1).trans
  rw [mul_add]
  exact (add_le_add (root_bound z) ((mul_le_of_le_one_left (abs_nonneg _) hw.2).trans hq)).trans he

def Bound (p : Point C δ) (z : ℂ) (d : ℝ) :=
  |p.a.o.s p.t| ≤ d ∧ p.value ≠ 0 ∧
    |spread p.value-p.shape| ≤ exp (d-2*p.floor) ∧
    weight z*|spread z-p.shape| ≤ exp d*p.loss z

theorem monotone (p : Point C δ) (z : ℂ) : Monotone (Bound p z) := by
  intro x y h h'
  exact ⟨h'.1.trans h,h'.2.1,h'.2.2.1.trans (exp_le_exp.mpr (sub_le_sub_right h _)),
    h'.2.2.2.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (loss_pos p z).le)⟩

theorem noiseless (ht : Tendsto (date ∘ w) atTop atTop) (hs : ScaleAt s (date ∘ w)) (hd : 0 < δ) :
    ∀ᶠ i in s.u, |(w i).a.o.s (w i).t| ≤ 10*s.height i ∧ (w i).value ≠ 0 ∧
      |spread (w i).value-(w i).shape| ≤ exp (10*s.height i-2*(w i).floor) := by
  obtain ⟨hc,h⟩ := locate ht hs hd
  obtain ⟨hn,he⟩ := h (μ := budget s w) (σ := value ∘ w)
    (hc.mono fun _ hi => ⟨hi.2.1,le_rfl⟩)
    (by simpa only [Function.comp_apply,sub_self] using CFast.zero s (budget s w))
  filter_upwards [hc,hn,he.estimate,s.top.eventually (eventually_ge_atTop 0)]
    with i hi hn' he' hp
  exact ⟨hi.1.trans (by linarith only [hp]),hn'.2,he'.trans
    (exp_le_exp.mpr (by unfold budget; linarith only [hp]))⟩

end Point

end
end Tidal.Ranging
