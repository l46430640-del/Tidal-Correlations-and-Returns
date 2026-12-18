import Tidal.Science.Cauchy
import Tidal.Poles.Blowup

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The two unmarked polar observers in the very same global
solution. Their proper time ends and their tides diverge even
though the counter never fires. -/

open Tidal.Frame Tides Vacuum
variable {δ d C σ l c x ε t : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem rest_matrix : Boost.matrix Poles.normal = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp +decide [Boost.matrix,Boost.spatialPart,Boost.cross,Poles.normal] <;> rfl

namespace Family
variable (p : Family δ d C σ l c u D)

def polarReading (x t : ℝ) := Symmetry.matrix (p.world 0).g 1
  (Weaver.radius ((p.f 0).o.T t,x)) (Boost.boost Poles.normal)

theorem polar_path (hs : sin x = 0) (X Y : ℝ) :
    let o := (p.f 0).o
    let f := fun _ : ℝ => x
    let v := fun _ : ℝ => Poles.normal
    let τ := Particle.proper o f v
    (∃ ξ η, ξ 0 = X ∧ η 0 = Y ∧ Fall (p.world 0).g o.T ξ η f τ v) ∧
      ∃ b, Tendsto τ atTop (𝓝 b) ∧ ∀ t ≥ 0, 0 < b-τ t ∧ b-τ t ≤ o.R t := by
  have h := p.experiment.base.1
  have hv := Poles.geodesic h.start hs
  have hp : Domain.patch (p.world 0).space (p.f 0).o c (fun _ => x) :=
    fun _ _ => Eventually.of_forall fun _ ht => p.radial_background ht _
  exact ⟨fall (p.world 0).regular hp hv X Y,
    _,Duration.finishes (Data.tail p.setup.family p.selection.base h) hv⟩

theorem polar_eq (x : ℝ) (ht : (p.f 0).o.a ≤ t) :
    let o := (p.f 0).o
    p.polarReading x t = Tides.physical (pose o t x) (lapse o t x) := by
  have hv : Poles.normal.unit := by norm_num [Poles.normal,Particle.Velocity.unit]
  rw [polarReading,Symmetry.reading (p.world 0).regular (Weaver.radius_pos _),
    show Weaver.radius ((p.f 0).o.T t,x) = site (p.f 0).o t x from
      Prod.ext ((p.f 0).o.area_eq ht) rfl,
    (p.unperturbed ht x).reading_eq (p.world 0).regular ht hv,Boost.rest,rest_matrix,
    Matrix.transpose_one,one_mul,mul_one]

theorem polar (hs : sin x = 0) (ht : 0 ≤ t) :
    let W := p.polarReading x t
    (∀ i j, (W i j).im = 0) ∧ Matrix.trace (W^2) ≠ 0 ∧
      (special W).im = 0 ∧ (special W).re ∈ Icc (0:ℝ) 1 := by
  have ha : (p.f 0).o.a ≤ t := p.experiment.base.1.start.trans_le ht
  have hp := lapse_pos ha x
  have hv := pose_valid ha x
  rw [p.polar_eq x ha]
  simp only [physical_nonzero hv hp,physical_index hv hp]
  refine ⟨?_,Poles.index ha hs⟩
  intro i j
  simp [Tides.physical,Weyl,(Poles.quiet ha hs).1 i j,← Complex.ofReal_pow,← Complex.ofReal_inv]

theorem polar_varies (hs : sin x = 0) (m : ℂ) :
    ¬ ∀ᶠ t in atTop, special (p.polarReading x t) = m := by
  intro h
  apply Poles.changes (o := (p.f 0).o) hs m
  filter_upwards [h,eventually_ge_atTop (p.f 0).o.a] with t ht ha
  rwa [p.polar_eq x ha,physical_index (pose_valid ha _) (lapse_pos ha _)] at ht

theorem polar_diverges (hs : sin x = 0) :
    Tendsto (fun t => (Matrix.trace (p.polarReading x t ^ 2)).re) atTop atTop := by
  apply (Poles.diverges (p.f 0).o hs).congr'
  filter_upwards [eventually_ge_atTop (p.f 0).o.a] with t ht
  rw [p.polar_eq x ht]
  rfl

end Family

end
end Tidal.Letter
