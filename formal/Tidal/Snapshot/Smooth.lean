import Tidal.Snapshot.Event

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Snapshot
noncomputable section
open scoped NNReal

open Real Tidal.Frame Tides
open scoped ComplexConjugate Classical
variable {k t u v w x y d θ σ ρ : ℝ} {z : ℂ} {M : Mat}

open Turn
variable {o : Orbit}

variable {K κ c α : ℝ}

open Geometry Quadrature Replica
variable {g f : Model} {q : Orbit} {T U : ℝ}

open scoped ContDiff

theorem smooth_rotation (h : Returns.Initial g o κ c θ) :
    ContDiff ℝ ∞ (rotation g κ θ) := by
  have hf := Returns.Evolves.smooth h.deriv
  have hp : ContDiff ℝ ∞ (fun T => Returns.state g κ θ T 2) :=
    (contDiff_apply ℝ ℝ 2).comp hf
  have hj : ContDiff ℝ ∞ (fun T => State.j (Returns.state g κ θ T)) :=
    (((contDiff_apply ℝ ℝ 0).comp hf).neg.exp).mul (((contDiff_apply ℝ ℝ 1).comp hf).sinh)
  have he : ContDiff ℝ ∞ (fun T => √(Returns.energy (Returns.state g κ θ T))) :=
    ((hp.pow 2).add (hj.pow 2)).sqrt (fun T => (factor h T).1.ne')
  have hs (T : ℝ) : √(Returns.energy (Returns.state g κ θ T)) ≠ 0 :=
    (sqrt_pos.mpr (factor h T).1).ne'
  unfold rotation spin
  simp only [Complex.mk_eq_add_mul_I]
  exact ((Complex.ofRealCLM.contDiff.comp (hp.div he hs)).add
    ((Complex.ofRealCLM.contDiff.comp (hj.div he hs)).mul contDiff_const)).mul contDiff_const

/-- An ambient extension of the two readings in the usual circular
coordinate. The shift of angular phase depends smoothly on area. -/
def coordinates (g : Model) (κ θ : ℝ) (p : ℝ × ℂ) :=
  (g.K^2*exp (4*p.1),rotation g κ θ p.1*p.2)

def inverse (g : Model) (κ θ : ℝ) (p : ℝ × ℂ) :=
  let T := log (p.1/g.K^2)/4
  (T,p.2/rotation g κ θ T)

theorem observed (h : Returns.Initial g o κ c θ) (T x : ℝ) :
    let a := decode (g.physical (T,x))
    (a.clock,a.bearing) = coordinates g κ θ (T,Circuit.turn (exp κ*x)) :=
  Prod.ext ((factor h T).2.2 x).1 ((factor h T).2.2 x).2

theorem invertible (h : Returns.Initial g o κ c θ) :
    ContDiff ℝ ∞ (coordinates g κ θ) ∧
    ContDiffOn ℝ ∞ (inverse g κ θ) {p | 0 < p.1} ∧
    Function.LeftInverse (inverse g κ θ) (coordinates g κ θ) ∧
    (∀ p, 0 < p.1 → coordinates g κ θ (inverse g κ θ p) = p) ∧
    ∀ p, 0 < (coordinates g κ θ p).1 ∧ ‖(coordinates g κ θ p).2‖ = ‖p.2‖ := by
  have hp := g.positive
  have h₀ (T : ℝ) := norm_ne_zero_iff.mp ((factor h T).2.1.trans_ne one_ne_zero)
  have hs := smooth_rotation h
  refine ⟨(contDiff_const.mul (contDiff_const.mul contDiff_fst).exp).prodMk
    ((hs.comp contDiff_fst).mul contDiff_snd),?_,?_,?_,?_⟩
  · have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => log (p.1/g.K^2)/4) {p | 0 < p.1} := by
      apply ContDiffOn.div_const
      refine (contDiff_fst.contDiffOn.div_const _).log ?_
      intro p ht
      exact (div_pos (show 0 < p.1 from ht) (by positivity)).ne'
    refine hd.prodMk ?_
    simp only [div_eq_mul_inv] at hd ⊢
    exact contDiff_snd.contDiffOn.mul ((hs.comp_contDiffOn hd).inv fun _ _ => h₀ _)
  · rintro ⟨T,z⟩
    simp only [inverse,coordinates,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp.ne'),log_exp,
      mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),mul_div_cancel_left₀ _ (h₀ T)]
  · rintro ⟨v,z⟩ (hv : 0 < v)
    simp only [inverse,coordinates,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
      exp_log (div_pos hv (sq_pos_of_pos hp)),mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne'),
      mul_div_cancel₀ _ (h₀ _)]
  intro p
  exact ⟨mul_pos (sq_pos_of_pos hp) (exp_pos _),by
    rw [coordinates,norm_mul,(factor h p.1).2.1,one_mul]⟩

end
end Tidal.Snapshot
