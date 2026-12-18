import Tidal.Torus.Translations

open Set Filter Topology Real
namespace Tidal.Torus
noncomputable section
open Tidal.Frame Tidal.Weaver Tidal.Vacuum
open scoped Classical ContDiff

/-! A vector at a point of the torus is written in lifted
coordinates. The coframe itself descends, not just the line element. -/

variable {g : Weaver.Metric} {R K : ℝ}

theorem periodic (s : Development L K g) (h : 0 < R) (v : Frame.Vector) :
    Function.Periodic (fun x => eval g (R,x) v) L := by
  intro x
  funext i
  cases i <;> simp only [eval,N,Bx,Vacuum.U,Vacuum.V,Weaver.Metric.m,s.U.period h x,s.A.period h x,
    s.α.period h x,s.β.period h x,s.G.period h x,s.H.period h x]

def forms (s : Development L K g) (h : 0 < R) (p : Space) (v : Frame.Vector) :=
  (periodic s h v).lift p.1

def metric (s : Development L K g) (h : 0 < R) (p : Space) (v w : Frame.Vector) : ℝ :=
  Frame.inner (forms s h p v) (forms s h p w)

theorem pullback (s : Development L K g) (h : 0 < R) (a : Lift) (v : Frame.Vector) :
    forms s h (point a) v = eval g (R,a.1) v := (periodic s h v).lift_coe _

theorem isometry (s : Development L K g) (h : 0 < R) (p : Space) (t : Group2)
    (v w : Frame.Vector) :
    metric s h (translate t p) v w = metric s h p v w := rfl

theorem spacelike (s : Development L K g) (h : 0 < R) (p : Space) {a b : ℝ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < metric s h p ⟨0,a,b,0⟩ ⟨0,a,b,0⟩ := by
  obtain ⟨z,rfl⟩ := onto p
  exact Symmetry.spacelike (p := (R,z.1)) g h hab

/-- The area coordinate is exactly the density of the orbit volume
relative to the Haar measure of mass one on the torus. -/
theorem cell (s : Development L K g) (h : 0 < R) (p : Space) :
    let x : Frame.Vector := ⟨0,1,0,0⟩
    let y : Frame.Vector := ⟨0,0,1,0⟩
    let m := metric s h p
    √(m x x*m y y-m x y^2) = R := by
  obtain ⟨a,rfl⟩ := onto p
  exact (congrArg Real.sqrt (Symmetry.cell g (R,a.1))).trans (sqrt_sq h.le)

open MeasureTheory

theorem orbit (s : Development L K g) (h : 0 < R) (a : Angle) :
    let x : Frame.Vector := ⟨0,1,0,0⟩
    let y : Frame.Vector := ⟨0,0,1,0⟩
    (∫ t : Group2, let m := metric s h (a,t); √(m x x*m y y-m x y^2)) = R := by
  dsimp only
  have hm : volume (univ : Set Group2) = 1 := by
    rw [Measure.volume_eq_prod,← univ_prod_univ,Measure.prod_prod]
    simp [Unit]
  simp_rw [cell s h]
  rw [integral_const,measureReal_def,hm]
  simp

end
end Tidal.Torus
