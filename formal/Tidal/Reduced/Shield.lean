import Tidal.Reduced.Compare
import Tidal.Horizon.Remaining

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon

/-- Dependence from a later slice on an earlier one. -/
theorem backward (hR : Remaining R V) (hg : Solution P g) (hG : Solution P' G)
    (ht : A ≤ B) (hv : ∀ t ∈ Icc A B, ∀ z, AreaWave.a g.v (t,z) ≤ V t)
    (he : ∀ y, |y-x| ≤ R A → full g (B,y) = full G (B,y)) :
    (g.record A).Germ (G.record A) x := by
  have hb := hR.backward A B (R A+R B)
  have hd : ∀ p ∈ cone (-B) (-A) x (fun s => R A+R B-R (-s)),
      |(-1 : ℝ)| * AreaWave.a g.v (-p.1,p.2) ≤ V (-p.1) := by
    intro p hp
    rw [abs_neg,abs_one,one_mul]
    exact hv _ ⟨by linarith only [hp.1.2],by linarith only [hp.1.1]⟩ _
  have hi := inside (backwards A B) hb hg hG hd (by simpa using he)
    (right_mem_Icc.mpr (neg_le_neg ht)) (y := x) (by simpa using hR.pos B)
  simpa using hi

theorem forward (hR : Remaining R V) (hg : Solution P g) (hG : Solution P' G)
    (hv : ∀ t ∈ Icc A B, ∀ z, AreaWave.a g.v (t,z) ≤ V t)
    (he : ∀ y, |y-x| ≤ r → full g (A,y) = full G (A,y))
    (hs : s ∈ Icc A B) (hy : |y-x| < r-R A+R s) :
    (g.record s).Germ (G.record s) y := by
  refine inside (forwards A B) (hR.forward A B (r-R A)) hg hG
    (x := x) (fun p hp => ?_) (by simpa using he) hs hy
  simpa [Horizon.shift] using hv _ hp.1 p.2

theorem shield (hR : Remaining R V) (hg : Solution P g) (hG : Solution P' G)
    (hv : ∀ t ∈ Icc A B, ∀ z, AreaWave.a g.v (t,z) ≤ V t)
    (he : ∀ y, |y-x| ≤ R A → full g (A,y) = full G (A,y)) (ht : A ≤ B) :
    (g.record B).Germ (G.record B) x :=
  forward hR hg hG hv he (right_mem_Icc.mpr ht) (by simpa using hR.pos B)

end
end Tidal.Reduced
