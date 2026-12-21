import Tidal.Reduced.Shield
import Tidal.Reduced.Light

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon
open Landing Collar
variable {u C H M : ℝ} {k : ℕ}

/-- Backward support is controlled by the radial speed alone. -/
theorem support (h : Solution P g) (hG : Solution P' G)
    (hv : ∀ s ∈ Icc A B, ∀ x, AreaWave.a g.v (s,x) ≤ V s)
    (hr : Remaining R V) (ht : A ≤ B)
    (hw : Tiling.confined a b P (G.record B) (g.record B)) (he : R A ≤ r) :
    Tiling.confined (a-r) (b+r) P (G.record A) (g.record A) := by
  intro x hx
  apply Piece.Germ.symm
  apply backward hr h hG ht hv
  intro y hy
  apply agree h hG
  apply Piece.Germ.symm
  apply hw
  intro i hi
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  exact hx i ⟨by linarith only [hi.1,hu,he],by linarith only [hi.2,hl,he]⟩

theorem Radial.support (h : Radial o κ c θ P g) (hG : Through P (clock o κ t) d G)
    (hr : Remaining R (rays g)) (ht : o.a ≤ s) (hs : s ≤ t)
    (hd : ∀ x, d.Valid x) (hw : Tiling.confined a b P d (base o (exp κ) c t θ))
    (he : R (clock o κ s) ≤ r) :
    Tiling.confined (a-r) (b+r) P (G.record (clock o κ s)) (g.record (clock o κ s)) := by
  apply Reduced.support h.toSolution hG.toSolution
    (fun _ hu x => (h.speed_eq ((time_mono le_rfl ht _).trans hu.1) x).le)
    hr (time_mono ht hs _) _ he
  rwa [World.inverse hG hd,h.slices _ (ht.trans hs)]

theorem Radial.safe (h : Radial o κ c θ P g) (hG : Solution P' G)
    (hr : Remaining R (rays g)) (ha : clock o κ o.a ≤ A)
    (he : ∀ y, |y-x| ≤ R A → full g (A,y) = full G (A,y)) (ht : A ≤ B) :
    (g.record B).Germ (G.record B) x :=
  shield hr h.toSolution hG (fun _ hu z => (h.speed_eq (ha.trans hu.1) z).le) he ht

theorem Radial.range (h : Radial o κ c θ P g) (hG : Solution P G)
    (hr : Recover.Strip o κ c θ t k G)
    (hk : 1 ≤ k) (hδ : exp (-3*clock o κ t) ≤ log 2)
    (ha : clock o κ o.a ≤ A) (hb : B ≤ clock o κ t) :
    ∀ u ∈ Icc A B, ∀ y, AreaWave.a G.v (u,y) ≤ 2*rays g u :=
  fun _ hu => h.doubled hr hG hk hδ ⟨ha.trans hu.1,hu.2.trans hb⟩

end
end Tidal.Reduced
