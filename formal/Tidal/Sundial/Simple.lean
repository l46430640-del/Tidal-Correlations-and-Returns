import Tidal.Sundial.All

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Sundial
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux
open scoped Classical Filter
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {v : ℝ → Velocity}
  {x C L B K δ t u c : ℝ} {i k : ℕ} {J : ℕ → ℕ}

open Residue Optics
variable {ι : Type} {j : ι → ℕ} {τ : ι → ℝ} {l : Filter ι}

open Spectral
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {H P h z q d α β : R}

theorem twice (u : Z R) : ns (-2*u) = 4*ns u := by
  have hh : ns (-2 : Z R) = 4 := by
    rw [show (2:Z R) = 1+1 by norm_num,ns_eq,QuadraticAlgebra.re_neg,
      QuadraticAlgebra.im_neg,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    norm_num [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [map_mul,hh]

/-- The two side lengths have ratio q. Repetition of the third
root forces a ratio of two, by tracelessness. -/
theorem simple (e : Sweep H P q d α β) (hu : h^2+z^2 = 1) (hq : q ≠ 2) :
    Simple (leading H P h z α β) (side H P h z β) (side H P h z α) := by
  have hc := e.circle (e.radius_eq hu)
  have hh := third_gap e hu
  refine ⟨?_,?_,fun he => hh.ne (congrArg ns he)⟩
  · intro he
    simp only [leading,side,← mul_add,← mul_neg] at he
    have hv : point H P h z-cx α = -2*(point H P h z-cx β) := by
      linear_combination -mul_left_cancel₀ (base_ne e) he
    have hh' := congrArg ns hv
    rw [twice,hc.z_a,hc.z_b,← mul_assoc] at hh'
    have ha := mul_right_cancel₀ hc.unit.ne' hh'
    have hb := e.ratio
    rw [ha,mul_div_cancel_right₀ _ hc.pos.ne'] at hb
    apply hq
    nlinarith only [hb,e.ordered]
  intro he
  unfold leading at he
  have hv : side H P h z β = -2*side H P h z α := by linear_combination -he
  rw [hv,twice] at hh
  linarith only [hh,ns_nonneg (side H P h z α)]

end
end Tidal.Sundial
