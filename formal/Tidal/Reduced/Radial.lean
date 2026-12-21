import Tidal.Reduced.Uniform
import Tidal.Moor.Existence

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

def canonical (o : Turn.Orbit) (κ c θ : ℝ) : World :=
  ⟨Meridian.sheet o κ θ,Recover.originalF o κ θ,Recover.originalQ o κ c θ⟩

theorem period_pos (hp : exp κ*P = 2*π) : 0 < P :=
  pos_of_mul_pos_right (show 0 < exp κ*P from hp.symm ▸ mul_pos two_pos pi_pos) (exp_pos _).le

theorem canonical_pulled (hp : exp κ*P = 2*π) (o : Turn.Orbit) (c θ : ℝ) :
    Pulled P (Barrier.clock o κ) (Barrier.rate o) (canonical o κ c θ) :=
  ⟨Meridian.driven hp o θ,Recover.smoothF ..,Recover.smoothQ ..,
    fun _ => Recover.originalF_time ..,fun _ => Recover.originalQ_time ..⟩

theorem canonical_eq (o : Turn.Orbit) (κ c θ s x : ℝ) :
    full (canonical o κ c θ) (s,x) =
      slice (Barrier.clock o κ s) (base o (exp κ) c (Barrier.time o s) θ) x := by
  rw [slice,Barrier.clock,Moor.radial (Barrier.active ..)]
  rfl

structure Radial (o : Turn.Orbit) (κ c θ P : ℝ) (g : World) : Prop extends Solution P g where
  freq : exp κ*P = 2*π
  slices : ∀ t, o.a ≤ t → g.record (clock o κ t) = base o (exp κ) c t θ

theorem rate_cont (o : Turn.Orbit) : Continuous (Barrier.rate o) := by
  rw [show Barrier.rate o = deriv (Barrier.clock o 0) from
    funext fun s => (Barrier.dclock o 0 s).deriv.symm]
  exact (Barrier.smooth_clock o 0).continuous_deriv (by simp)

theorem radial (hp : exp κ*P = 2*π) (o : Turn.Orbit) (c θ : ℝ) :
    ∃ g, Radial o κ c θ P g := by
  have hv (t) (ht : o.a ≤ t) := base_valid ht (exp_pos κ).ne' c θ
  obtain ⟨g,hg⟩ := global (A := clock o κ o.a) (hv _ le_rfl)
    (Tiling.periodic hp o c _ θ) (period_pos hp) (by
      rw [Moor.radial le_rfl]
      exact ⟨0,Moor.energy_radial le_rfl κ θ 0⟩)
  have hi (x : ℝ) : full (canonical o κ c θ) (0,x) = full g (Barrier.clock o κ 0,x) := by
    rw [canonical_eq]
    simpa [Barrier.clock,Barrier.time] using (through hg x).symm
  refine ⟨g,hg.toSolution,hp,fun t ht => ?_⟩
  refine World.inverse (P := P) ?_ (hv t ht)
  apply through_of_full hg.toSolution
  intro x
  have he := (canonical_pulled hp o c θ).unique (period_pos hp) (rate_cont o)
    (Barrier.dclock o κ) hg.toSolution hi (sqrt_nonneg (t-o.a)) x
  rw [canonical_eq,Barrier.clock,show Barrier.time o (√(t-o.a)) = t by
    rw [Barrier.time,sq_sqrt (sub_nonneg.mpr ht),add_sub_cancel]] at he
  exact he.symm

namespace Radial
variable (h : Radial o κ c θ P g)
include h

theorem through (ht : o.a ≤ t) :
    Through P (clock o κ t) (base o (exp κ) c t θ) g :=
  h.slices t ht ▸ h.toSolution.through _

theorem light (ht : o.a ≤ t) (x : ℝ) :
    AreaWave.a g.v (clock o κ t,x) = exp (-clock o κ t)/o.n t :=
  speed_at (base_valid ht (exp_pos κ).ne' c θ) (h.through ht).start _

theorem active (ht : o.a ≤ t) (x : ℝ) :
    0 < Moor.energy (Evolve.row g.v (clock o κ t)) x := by
  rw [(h.through ht).start,Moor.radial ht]
  exact Moor.energy_radial ht _ _ _

end Radial

end
end Tidal.Reduced
