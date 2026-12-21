import Tidal.Ranging.Reading

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Letter.Tilt

theorem clocks (hK : 0 < K) (ht : 4 ≤ x) (hd : 10*K*log x ≤ x)
    (he : |u-x| ≤ 5*(K*log x)) (hs : |t-x| ≤ 5*(K*log x)) :
    K*log x ≤ 42*K*log u ∧ K*log x-2*min x t ≤ 42*K*log u-2*u := by
  have hp : 0 < x := by linarith
  have hh : 0 < u := by linarith only [ht,hd,(abs_le.mp he).1]
  have hl : log x ≤ 2*log u := by
    rw [show (2:ℝ) = (2:ℕ) by norm_num,← log_pow]
    exact log_le_log hp (by nlinarith only [ht,hd,(abs_le.mp he).1,sq_nonneg (u-2)])
  have hk := mul_le_mul_of_nonneg_left hl hK.le
  have hn := mul_nonneg hK.le (log_nonneg (show 1 ≤ x by linarith))
  constructor
  · linarith only [hk,hn]
  rcases min_choice x t with h|h <;> rw [h] <;>
    linarith only [hk,hn,(abs_le.mp he).2,(abs_le.mp hs).1]

structure Calibrated (a : Train) (i : ℕ) (t θ u K : ℝ) : Prop where
  size : S (pose a.o t θ) ≠ 0
  exact : ∀ V : Particle.Velocity, V.unit →
    |Spectral.ratio (Boost.rest (pose a.o t θ) (lapse a.o t θ) V)-q a.r i| ≤ exp (K*log u-2*u)
  noisy : ∀ σ, weight σ*|spread σ-q a.r i| ≤
    exp (K*log u)*(exp (-2*u)+‖σ-S (pose a.o t θ)‖)

theorem Reading.compare (h : Reading a i t θ K) (hK : 0 < K) (ht : 4 ≤ a.T i)
    (hd : 10*K*log (a.T i) ≤ a.T i) (hu : |u-a.T i| ≤ 5*(K*log (a.T i)))
    (hs : |a.o.T t-a.T i| ≤ 5*(K*log (a.T i))) :
    Calibrated a i t θ u (42*K) := by
  obtain ⟨h₁,h₂⟩ := clocks hK ht hd hu hs
  refine ⟨h.nonzero,fun V hv => (h.all V hv).2.1.trans (exp_le_exp.mpr h₂),fun σ => ?_⟩
  refine (h.index σ).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (by rw [← exp_add,← exp_add,exp_le_exp]; unfold earlier; linarith only [h₂])
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h₁) (norm_nonneg _))

end
end Tidal.Ranging
