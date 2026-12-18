import Tidal.Vacuum.Observer

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! A periodic development for the entire smooth curve of Cauchy data. -/

structure World (u : Flux.Base) (c l r ε : ℝ) where
  g : Weaver.Metric
  regular : Cylinder g
  data : Initial g u c l r ε

variable {u : Flux.Base} {c l r ε : ℝ}

theorem worlds (hp : u 1 ≠ 0) (hr : 0 < r) (c l : ℝ) :
    Nonempty (∀ ε, World u c l r ε) := by
  have h := fun ε => compatible hr hp c l ε
  choose g s hi using fun ε => develop (h ε)
  exact ⟨fun ε => ⟨g ε,s ε,by
    intro x
    rw [start_eq]
    exact state_initial (s ε) (h ε) (hi ε) x⟩⟩

namespace World
variable (z : World u c l r ε)

def space := z.regular.solution (u 0)

theorem evolves : Global z.space (Domain.initial u c l r ε) := z.regular.global z.data

theorem vacuum {p : Point} (hp : 0 < p.1) (i j : Axis) :
    (contract fun m => riemann z.g p m i j m) = 0 :=
  coordinate_vacuum z.regular hp i j

theorem twist (p : Point) (hp : 0 < p.1) (a b : ℝ) : Vacuum.twist z.g p a b = b :=
  twist_eq _ hp a b

theorem initial (x : ℝ) :
    (∀ d : Frame.Vector, d.o = 0 →
      eval z.g (Data.area u,x) d = Data.basis u c x d) ∧
    second z.g (Data.area u,x) = Data.k u l r ε x ∧
    U z.g (Data.area u,x) = 1 ∧ N z.g (Data.area u,x) = Data.ell u/Data.density l r ε x := by
  refine ⟨fun d hd => ?_,z.data.second_eq z.regular _,z.data.unit z.regular _,
    z.data.lapse z.regular _⟩
  rw [z.data.values z.regular]
  rw [show d.o/Data.density l r ε x = d.o by simp [hd]]

theorem inhomogeneous (hp : u 1 ≠ 0) :
    Data.defect (second z.g (Data.area u,0)) <
    Data.defect (second z.g (Data.area u,π/2)) := by
  rw [z.data.second_eq z.regular,z.data.second_eq z.regular]
  exact Data.varying hp l r ε

end World

end
end Tidal.Vacuum
