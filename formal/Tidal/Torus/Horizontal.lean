import Tidal.Torus.Metric

open Set Filter Topology Real
namespace Tidal.Torus
noncomputable section
open Tidal.Frame Tidal.Weaver Tidal.Vacuum
open scoped Classical ContDiff

/-! Quotient lengths from the minimum over lifts, using the physical
metric even when the connection coefficients G,H are nonzero. -/

open Axis MeasureTheory
local instance : Fact (0 < L) := ⟨Weaver.pos⟩
variable {g : Weaver.Metric} {R : ℝ} (s : Cylinder g) (h : 0 < R)

def density (a : Angle) : ℝ := forms s h (a,0) ⟨0,0,0,1⟩ B

theorem density_lift (x : ℝ) : density s h (base x) = Bx g (R,x) := mul_one _

theorem positive (a : Angle) : 0 < density s h a := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
  exact (Bpos s (p := (R,x)) h).trans_eq (density_lift s h x).symm

def liftSquares (p : Space) (b : ℝ) : Set ℝ :=
  {z | ∃ d : Frame.Vector, d.o = 0 ∧ d.b = b ∧ z = metric s h p d d}

theorem least (p : Space) (b : ℝ) :
    IsLeast (liftSquares s h p b) ((density s h p.1*b)^2) := by
  obtain ⟨a,rfl⟩ := onto p
  let q := (R,a.1)
  change IsLeast _ ((density s h (base a.1)*b)^2)
  rw [density_lift]
  constructor
  · refine ⟨⟨0,-g.G q*b,-g.H q*b,b⟩,rfl,rfl,?_⟩
    simp only [metric,pullback,Frame.inner,eval,q]
    ring
  rintro z ⟨d,ho,hb,rfl⟩
  simp only [metric,pullback,Frame.inner,eval,ho,hb]
  nlinarith only [sq_nonneg (Vacuum.U g q*(d.x+g.G q*b+g.A q*(d.y+g.H q*b))),
    sq_nonneg (Vacuum.V g q*(d.y+g.H q*b))]

def length (E : Set Angle) : ℝ := ∫ a in E, density s h a

theorem initial {u : Flux.Base} {c : ℝ} (s : Cylinder g)
    (hm : ∀ x, ∀ v : Frame.Vector, v.o = 0 →
      eval g (Data.area u,x) v = Data.basis u c x v) (E : Set Angle) :
    length s (Data.area_pos u) E = Data.width u*volume.real E := by
  have he : density s (Data.area_pos u) = fun _ => Data.width u := by
    funext a
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    change eval g (Data.area u,x) ⟨0,0,0,1⟩ B = _
    rw [hm x _ rfl,Data.basis,mul_one]
  rw [length,he,setIntegral_const,smul_eq_mul,mul_comm]

end
end Tidal.Torus
