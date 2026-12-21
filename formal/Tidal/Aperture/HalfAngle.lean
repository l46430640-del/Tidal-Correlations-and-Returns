import Tidal.Prism.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

/-- Signed angle from the incoming pole. Positive and negative u
parameterize the two semicircles without a change of orientation. -/
def angle (w u : ℝ) := 2*arctan (exp (-w)*u)
def path (u : ℝ) : ℂ := ⟨(u^2-1)/(u^2+1),2*u/(u^2+1)⟩

theorem tan_eq (w u : ℝ) : exp w * tan (angle w u/2) = u := by
  rw [angle,mul_div_cancel_left₀ _ two_ne_zero,tan_arctan,exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']

theorem trig (x : ℝ) : cos (2*arctan x) = (1-x^2)/(1+x^2) ∧
    sin (2*arctan x) = 2*x/(1+x^2) := by
  rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity)]
  constructor
  · field_simp
    ring
  rw [sin_two_mul,sin_arctan,cos_arctan,← mul_div_assoc (2:ℝ) x,div_mul_div_comm,← sq,sq_sqrt (by positivity)]
  ring

theorem shape (w u : ℝ) :
    cone w (angle w u) = exp (-w)*(1+u^2)/(1+(exp (-w)*u)^2) := by
  rw [cone,angle,(trig _).1,Real.sinh_eq,Real.cosh_eq,exp_neg]
  field_simp
  ring

theorem pair_angle (w u : ℝ) :
    (⟨tilt w (angle w u),spin w (angle w u)⟩ : ℂ) = path u := by
  rw [tilt,spin,shape,angle,(trig _).1,(trig _).2]
  apply Complex.ext
  · simp only [path,Real.sinh_eq,Real.cosh_eq,exp_neg]
    field_simp
    ring
  simp only [path]
  field_simp
  ring

theorem opposite (w θ : ℝ) :
    cone (-w) (π+θ) = cone w θ ∧
    tilt (-w) (π+θ) = -tilt w θ ∧ spin (-w) (π+θ) = -spin w θ := by
  have he : cone (-w) (π+θ) = cone w θ := by
    simp [cone,cos_add,cosh_neg,sinh_neg]
  rw [tilt,spin,he]
  simp [tilt,spin,cos_add,sin_add,cosh_neg,sinh_neg]
  constructor <;> ring

def turn (d θ : ℝ) := if d = 1 then θ else π+θ

theorem rotate (hd : d = 1 ∨ d = -1) (w θ : ℝ) :
    cone (d*w) (turn d θ) = cone w θ ∧
    Prism.oriented d (tilt (d*w) (turn d θ)) (spin (d*w) (turn d θ)) =
      (⟨tilt w θ,spin w θ⟩ : ℂ) := by
  rcases hd with rfl|rfl
  · simp [turn,Prism.oriented]
  have hh := opposite w θ
  norm_num [turn,hh.1,hh.2.1,hh.2.2,Prism.oriented]
  apply Complex.ext <;> simp

end
end Tidal.Aperture
