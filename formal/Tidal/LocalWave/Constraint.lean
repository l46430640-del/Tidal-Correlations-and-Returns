import Tidal.LocalWave.Energy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}

namespace Flow
variable (h : Flow B R e u)
include h
variable [FiniteDimensional ℂ X]

theorem momentum (he : e ∈ R) :
    Time B (constraint e u) (fun _ _ => 0) := by
  have hd := ((h.time .d).spatial (h.reg .d) h.d_regular he).eq
    (dg := fun z x => dVelocityX z.2 (u z x) (jet e u z x)) (h.d_space.value h.d_regular)
  have h₁ := (hd.left 2).add ((h.time .w).mul (h.time .s))
  have h₂ := (h.time .p).mul (h.time .m)
  apply (((h.time .l).exp.mul h₁).add h₂).point
  intro z x
  exact cancel z.2 (u z x) (jet e u z x)

theorem exact_of_slice (he : e ∈ R) {a : α → ℝ}
    (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i)
    (hz : ∀ᶠ z in (B.base.space X).l, constraint e u (z.1,a z.1) z.2 = 0) :
    Exact B R e u := ⟨h,(h.momentum he).final ha hz⟩

theorem exact_of_decay (he : e ∈ R) (hr : ∀ᶠ i in B.base.l, B.times i ∈ atTop)
    (hz : Tiny (B.space X) (fun z => z.1.2) (fun z => constraint e u z.1 z.2)) :
    Exact B R e u := ⟨h,(h.momentum he).vanish hr hz⟩

end Flow

end
end Tidal.LocalWave
