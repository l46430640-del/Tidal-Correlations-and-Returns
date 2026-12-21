import Tidal.LocalWave.Equation
import Tidal.Strip.Primitive

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}
  {Q : α × ℝ → X → ℂ}

def flux (u : α × ℝ → X → State) (z : α × ℝ) (x : X) :=
  other z.2 (u z x) * invn (u z x) * u z x .m

structure Potential (B : Band α) (R : Submodule ℝ X) (e : X)
    (u : α × ℝ → X → State) (Q : α × ℝ → X → ℂ) : Prop where
  reg : Regular B R Q
  time : Time B Q (flux u)
  space : Space B e Q (fun z x => u z x .p)

theorem Flow.polarization (h : Flow B R e u) :
    Space B e (flux u) (fun z x => velocity e u z x .p) := by
  have hT := Space.constant (B := B) (e := e) (fun z => (z.2:ℂ))
  have hZ := ((hT.add h.heightX).left (-2)).exp
  apply ((hZ.mul (h.space .l).neg.exp).mul (h.space .m)).point
  intro z x
  simp only [velocity,rhs,other,invn]
  ring

theorem Flow.potential_at_infinity [FiniteDimensional ℂ X] (h : Flow B R e u)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) (hb : ∀ᶠ i in B.base.l, B.times i ∈ atTop)
    (hf : Fast B R (flux u)) (hp : Fast B R (fun z x => u z x .p)) :
    ∃ Q, Fast B R Q ∧ Potential B R e u Q := by
  obtain ⟨Q,hQ,ht,_⟩ := hf.primitive he hen
  have hd := (ht.spatial hQ.1 hf.1 he).eq
    (dg := fun z x => velocity e u z x .p) (h.polarization.value hf.1)
  have h₀ := (hd.sub (h.time .p)).point (dg := fun _ _ => 0) fun _ _ => sub_self _
  have h' := Time.vanish h₀ hb ((hQ.spatial he).sub hp).2
  exact ⟨Q,hQ,hQ.1,ht,(hQ.1.space e).eq (h'.mono fun _ hi => sub_eq_zero.mp hi)⟩

end
end Tidal.LocalWave
