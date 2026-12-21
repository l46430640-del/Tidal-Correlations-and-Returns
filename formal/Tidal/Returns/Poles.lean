import Tidal.Returns.Polar

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State
open scoped ContDiff Classical
variable {x y : State} {a b t u A B K κ c θ P : ℝ} {f : ℝ → State} {o : Orbit}

open Weaver Quadrature Geometry Replica
variable {s : Model} {r : Reference} {F C T z : ℝ}

open Tidal.Frame Tides
variable {v L d D τ : ℝ}

def Quiet (s : Model) (z : ℝ) :=
  (∀ T, FreeFall.Parallel s (fun _ => z) (fun _ => Poles.normal) T) ∧
  (∀ T, (∀ i j, (s.physical (T,z) i j).im = 0) ∧
    (s.index (T,z)).im = 0 ∧ (s.index (T,z)).re ∈ Icc (0:ℝ) 1) ∧
  (∀ a, ¬ ∀ᶠ T in atTop, s.index (T,z) = a) ∧
  Tendsto (fun T => (s.scalar (T,z)).re) atTop atTop

namespace Initial
variable (h : Initial s o κ c θ)
include h

theorem point (T z : ℝ) :
    ∃ w : Orbit, ∃ t, Copy s (Returns.base w κ c θ) t z ∧
      (Returns.base w κ c θ).clock t = T := by
  obtain ⟨w,_,ht,hg⟩ := h.entire T
  let R := Returns.base w κ c θ
  exact ⟨w,_,(represents hg).copy (R.time_mem T)
    (.of_forall fun _ => ⟨fun _ => rfl,rfl,rfl⟩),Reference.right ht⟩

theorem poles (hs : sin (θ+exp κ*z) = 0) : Quiet s z := by
  have hn := (represents h.radial).normal (s := s) z
  refine ⟨fun T => ?_,fun T => ?_,variation hn hs,strong hn hs⟩
  · obtain ⟨w,t,hc,rfl⟩ := h.point T z
    exact stationary hc hs
  obtain ⟨w,t,hc,rfl⟩ := h.point T z
  exact still hc hs

end Initial

end
end Tidal.Returns
