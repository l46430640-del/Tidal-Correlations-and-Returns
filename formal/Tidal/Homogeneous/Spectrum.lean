import Tidal.Homogeneous.Roots
import Tidal.Island.Reading
import Tidal.Endpoint.Kasner

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}
open Endpoint (Probe expansion L)
open Island (reading waves)
open scoped Matrix

theorem Branch.observation (h : Branch P g) (t x : ℝ) :
    reading g t x = (LocalWave.rest (velocity g t),exp (twist g t),0) := by
  have hv (x) : waves g t x = LocalWave.rest (velocity g t) := by
    obtain ⟨h₀,h₁,h₂⟩ := h.quiet t x
    have hh : w g.v (t,x) = velocity g t := by rw [w,h.sheet]; rfl
    rw [waves,h₀,h₁,h₂,hh]
    funext i
    fin_cases i <;> rfl
  have he : g.twist (t,x) = twist g t := by rw [World.twist,b,h.sheet]; rfl
  simp only [Island.reading,hv,he,deriv_const',mul_zero]
  rfl

theorem lapse (g : World) (t : ℝ) :
    2*density g t * L (LocalWave.rest (velocity g t),exp (twist g t),0) =
      momentum g t+2*energy g t := by
  have hh : exp (twist g t)^2 = 2*strength g t := by
    rw [sq,← exp_add,← two_mul,charge]
  simp [L,Endpoint.frame,Tidal.Frame.tr,Vacuum.full,Vacuum.form,LocalWave.rest,
    hh,energy,momentum]
  ring

def block (p n H D : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p,0,0; 0,2*n+p,-n*D; 0,-n*D,p+2*H-2*n]

theorem Branch.expansion_block (h : Branch P g) (t x : ℝ) :
    (momentum g t+2*energy g t) • expansion (reading g t x) =
      block (momentum g t) (density g t) (energy g t) (exp (twist g t)) := by
  let W : Probe := (LocalWave.rest (velocity g t),exp (twist g t),0)
  have hl := Endpoint.positive W
  rw [h.observation,expansion,smul_smul]
  have he : (momentum g t+2*energy g t) * (2*L W)⁻¹ = density g t := by
    rw [← lapse]
    change 2*density g t*L W*(2*L W)⁻¹ = _
    field_simp
  rw [he]
  have hh : 2*density g t * L W = momentum g t+2*energy g t := lapse ..
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block,LocalWave.rest,momentum] <;>
    first | ring1 | (unfold W momentum at hh; linarith)

theorem determinant {p n H D : ℝ} (hs : α+β = H) (hp : 4*α*β = p^2)
    (he : (n*D)^2 = 4*n*(H-n)-p^2) (l : ℝ) :
    Matrix.det (block p n H D - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (-p-l)*(p+2*β-l)*(p+2*α-l) := by
  simp [Matrix.det_fin_three,block]
  linear_combination (l+p)*he + (l+p)*hp + 2*(l+p)*(p-l)*hs

theorem Branch.spectrum (h : Branch P g) (r : Roots g α β) (t x l : ℝ) :
    let p := momentum g t
    let H := energy g t
    Matrix.det ((p+2*H) • expansion (reading g t x) - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (-p-l)*(p+2*β-l)*(p+2*α-l) := by
  dsimp only
  rw [h.expansion_block]
  apply determinant (r.sum t) (r.prod t)
  rw [constraint,mul_pow,sq (exp _),← exp_add,← two_mul,charge,φ]
  ring

end
end Tidal.Homogeneous
