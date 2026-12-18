import Tidal.Vacuum.Slope

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Orthonormal coframes in the time coordinate T = -log R. -/

open Axis
variable {g : Weaver.Metric} {p : Point}

def N (g : Weaver.Metric) (p : Point) := p.1*exp (g.β p)*exp (-g.U p)
def Bx (g : Weaver.Metric) (p : Point) := N g p/(p.1*g.m p)
def U (g : Weaver.Metric) (p : Point) := exp (g.U p)
def V (g : Weaver.Metric) (p : Point) := p.1*exp (-g.U p)

def eval (g : Weaver.Metric) (p : Point) (d : Frame.Vector) : Axis → ℝ
  | O => N g p*d.o
  | Axis.X => U g p*(d.x+g.G p*d.b+g.A p*(d.y+g.H p*d.b))
  | Y => V g p*(d.y+g.H p*d.b)
  | B => Bx g p*d.b

def dual (g : Weaver.Metric) (p : Point) : Axis → Frame.Vector
  | O => ⟨1/N g p,0,0,0⟩
  | Axis.X => ⟨0,1/U g p,0,0⟩
  | Y => ⟨0,-g.A p/V g p,1/V g p,0⟩
  | B => ⟨0,-g.G p/Bx g p,-g.H p/Bx g p,1/Bx g p⟩

theorem Npos (g : Weaver.Metric) (hp : 0 < p.1) : 0 < N g p :=
  mul_pos (mul_pos hp (exp_pos _)) (exp_pos _)

theorem Bpos (s : Cylinder g) (hp : 0 < p.1) : 0 < Bx g p :=
  div_pos (Npos g hp) (mul_pos hp (s.mpos hp))

theorem Upos (g : Weaver.Metric) (p : Point) : 0 < U g p := exp_pos _

theorem Vpos (g : Weaver.Metric) (hp : 0 < p.1) : 0 < V g p := mul_pos hp (exp_pos _)

theorem area (g : Weaver.Metric) (p : Point) : U g p*V g p = p.1 := by
  rw [U,V,exp_neg]
  field_simp

theorem F_eq (g : Weaver.Metric) (p : Point) : g.F p = exp (-g.U p)^2 := by
  rw [Weaver.Metric.F,Weaver.Metric.Y,two_mul,exp_add,exp_neg]
  field_simp

theorem light (s : Cylinder g) (hp : 0 < p.1) : Bx g p*p.1*g.m p = N g p := by
  rw [mul_assoc,Bx,div_mul_cancel₀ _ (mul_pos hp (s.mpos hp)).ne']

theorem values_eq (s : Cylinder g) (hp : 0 < p.1) (d : Frame.Vector) :
    valuesAt p.1 (g.state p) d = eval g p d := by
  have hm := s.mpos hp
  have hφ : √(g.φ p) = g.D p/g.m p := sqrt_sq (div_pos (g.Dpos hp) hm).le
  have hf : √(g.F p) = exp (-g.U p) := by rw [F_eq,sqrt_sq (exp_pos _).le]
  funext i
  cases i <;>
    simp only [valuesAt,Weaver.Metric.state,pack,Matrix.cons_val,hφ,hf,eval,Bx,N,U,V,
      Weaver.Metric.D,exp_neg] <;> field_simp

theorem coframe (s : Cylinder g) (hp : 0 < p.1) (i j : Axis) :
    eval g p (dual g p i) j = if i = j then 1 else 0 := by
  have hl := Npos g hp
  have hu := Upos g p
  have hv := Vpos g hp
  have hb := Bpos s hp
  cases i <;> cases j <;> simp [eval,dual,hu.ne',hv.ne'] <;> field_simp <;> ring

theorem orthonormal (s : Cylinder g) (hp : 0 < p.1) (i j : Axis) :
    Frame.inner (eval g p (dual g p i)) (eval g p (dual g p j)) =
      if i = j then Frame.sign i else 0 := by
  cases i <;> cases j <;> simp [Frame.inner,coframe s hp,Frame.sign]

theorem physical (s : Cylinder g) (A : ℝ) (p : Point) (d : Frame.Vector) :
    normSq p.1 ((s.solution A).field p) d =
      Frame.inner (eval g (radius p) d) (eval g (radius p) d) := by
  unfold normSq
  rw [← values_eq s (radius_pos p)]
  rfl

end
end Tidal.Vacuum
