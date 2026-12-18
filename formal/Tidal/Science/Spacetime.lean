import Tidal.Science.Geometry
import Tidal.Science.Result

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The geometric data underlying the two records. Time in the
Gram-matrix derivatives is proper time; the normal points to the future. -/

open Symmetry
open scoped ContDiff
namespace Family
variable {δ d C σ l c ε : ℝ} {u : Flux.Base} {D : Set ℝ}
variable (p : Family δ d C σ l c u D)

structure Geometry : Prop where
  cover : (1-δ)*Data.width u*volume.real (Icc 0 (2*π)) <
    Data.width u*volume.real (Data.first d ∪ Data.second d)
  disjoint : Disjoint (Data.first d) (Data.second d)
  regular : ∀ ε, Weaver.Cylinder (p.world ε).g
  vacuum : ∀ ε, ∀ q : Weaver.Point, 0 < q.1 → ∀ i j,
    (Frame.contract fun a => tensor (p.world ε).g 1 q a i j a) = 0
  symmetry : ∀ ε, ∀ q : Weaver.Point, 0 < q.1 → ∀ a b i j,
    Frame.sign j * nabla (p.world ε).g q i (field (p.world ε).g a b) j +
    Frame.sign i * nabla (p.world ε).g q j (field (p.world ε).g a b) i = 0
  twist : ∀ ε, ∀ q : Weaver.Point, 0 < q.1 → ∀ a b, flux (p.world ε).g q a b = b
  metric : ∀ ε x, ∀ a : Frame.Vector, a.o = 0 →
    Vacuum.eval (p.world ε).g (Data.area u,x) a = Data.basis u c x a
  second : ∀ ε x, Vacuum.second (p.world ε).g (Data.area u,x) = Data.k u l (Data.margin d) ε x
  smooth : ∀ i j, ContDiff ℝ ∞ (fun a : ℝ × ℝ =>
    Vacuum.second (p.world a.1).g (Data.area u,a.2) i j)
  varying : ∀ ε, Data.defect (Vacuum.second (p.world ε).g (Data.area u,0)) <
    Data.defect (Vacuum.second (p.world ε).g (Data.area u,π/2))
  support : ∀ ε, ∀ x, -Data.margin d < sin x →
    Vacuum.second (p.world ε).g (Data.area u,x) = Vacuum.second (p.world 0).g (Data.area u,x)
  generator : ∀ ε x, HasDerivAt
    (fun s => length (p.world ε).g (normal (p.world ε).g (u 0) x s)) (-Data.P u x/(2*Data.ell u)) 0
  profile : ∀ ε x, log (expansion (p.world ε).g (u 0) x) -
    log (expansion (p.world 0).g (u 0) x) = ε*Data.bump (Data.margin d) x
  perturbation : ∀ ε, ∀ x ∈ Data.second d, log (expansion (p.world ε).g (u 0) x) -
    log (expansion (p.world 0).g (u 0) x) = ε

theorem geometry : p.Geometry := by
  have ha := p.setup.arcs
  have hr := ha.buffer
  have he (a x) := ((p.world a).initial x).2.1
  refine ⟨ha.length u,ha.disjoint,fun ε => (p.world ε).regular,fun ε q hq i j => ?_,
    fun ε _ hq => killing (p.world ε).regular hq,
    fun ε _ hq => Symmetry.twist (p.world ε).regular hq,
    fun ε x => ((p.world ε).initial x).1,he,fun i j => ?_,
    fun ε => (p.world ε).inhomogeneous (Data.nonzero p.selection.base),
    fun ε x hx => ?_,fun ε x => ?_,fun ε x => ?_,fun ε x hx => ?_⟩
  · simpa only [Symmetry.unit] using Symmetry.vacuum one_pos (p.world ε).regular hq i j
  · simp only [he]
    exact Data.smooth hr u l i j
  · rw [he,he]
    exact Data.supported hr hx u l ε
  · have h := normal_rate (p.world ε) x
    rwa [he,Data.generator] at h
  · rw [area_rate,area_rate]
    exact Data.change ..
  rw [area_rate,area_rate]
  exact Data.amplitude hr (by linarith [ha.lower hx]) u l ε

end Family

end
end Tidal.Letter
