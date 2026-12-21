import Tidal.Reduced.Fields

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}

theorem same (h : full g (A,x) = full G (A,x)) :
    (g.record A).Same (G.record A) x := by
  obtain ⟨hv,hf,hq⟩ := (join_eq ..).mp h
  refine ⟨fun i => ?_,?_,hq⟩
  · cases i <;> simp [World.record,Evolve.cut,World.density,World.ell,AreaWave.l,
      AreaWave.w,AreaWave.u,AreaWave.z,hf,hv]
  simp [World.record,Evolve.cut,World.twist,AreaWave.b,hv]

theorem agree (hg : Solution P g) (hG : Solution P' G)
    (h : (g.record A).Germ (G.record A) x) : full g (A,x) = full G (A,x) :=
  (through (hg.through A) _).trans ((germ h _).trans (through (hG.through A) _).symm)

theorem move (A x z : ℝ) (d : Collar.Piece) :
    slice A (d.move z) x = slice A d (x+z) :=
  (join_eq ..).mpr ⟨Moor.move ..,rfl,rfl⟩

theorem periodic (h : Solution P g) (A : ℝ) :
    Function.Periodic (fun x => full g (A,x)) P := (sol h).period A

theorem scaled (p : Stability.Basis Index) (i : Index)
    (hv : |v| * speed p.2 ≤ c) : |v * system.V p i| ≤ c := by
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (velocity _ _) (abs_nonneg _)).trans hv

theorem light (g : World) (p : Point) :
    speed (full g p) = AreaWave.a g.v p := rfl

open Horizon

/-- Different ambient periods are allowed. The two potentials
are included in the domain of agreement. -/
theorem domain (ht : Timing A B τ σ) (hr : Shrinks A B R V)
    (hg : Solution P g) (hG : Solution P' G)
    (hv : ∀ p ∈ cone A B x R, |σ p.1| * AreaWave.a g.v (shift τ p) ≤ V p.1)
    (h₀ : ∀ y, |y-x| ≤ R A → full g (τ A,y) = full G (τ A,y))
    (hp : p ∈ cone A B x R) : full g (shift τ p) = full G (shift τ p) :=
  Horizon.compare ht hr (sol hg) (sol hG) (fun q hq i => scaled _ i (hv q hq)) h₀ hp

theorem inside (ht : Timing A B τ σ) (hr : Shrinks A B R V)
    (hg : Solution P g) (hG : Solution P' G)
    (hv : ∀ p ∈ cone A B x R, |σ p.1| * AreaWave.a g.v (shift τ p) ≤ V p.1)
    (h₀ : ∀ y, |y-x| ≤ R A → full g (τ A,y) = full G (τ A,y))
    (hs : s ∈ Icc A B) (hy : |y-x| < R s) :
    (g.record (τ s)).Germ (G.record (τ s)) y := by
  have he : Continuous (fun z => |z-x|) := by fun_prop
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds hy)] with z hz
  exact same (domain ht hr hg hG hv h₀ (p := (s,z)) ⟨hs,hz.le⟩)

end
end Tidal.Reduced
