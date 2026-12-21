import Tidal.LocalWave.Slice
import Tidal.LocalWave.Potential
import Tidal.Strip.FiniteIntegral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State}
variable {s : Scale α} {a b : α → ℝ}
  {r t w : α → X → State}
variable {p : α → X → ℂ} {Q : α × ℝ → X → ℂ}

def Primitive (s : Scale α) (e : X) (r : α → X → State) (p : α → X → ℂ) :=
  ∀ᶠ z in (s.space X).l, Jets.D e (p z.1) z.2 = r z.1 z.2 .p

theorem Primitive.congr (hp : Primitive s e r p)
    (h : ∀ᶠ z in (s.space X).l, r z.1 z.2 = t z.1 z.2) : Primitive s e t p :=
  (Filter.Eventually.and hp h).mono fun _ h' => h'.1.trans (congrFun h'.2 .p)

theorem Potential.slice (q : Potential B R e u Q) (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Primitive B.base e (fields u a) (fun i => Q (i,a i)) :=
  ((Band.at_time ha).space X).tends.eventually (q.space.value q.reg)

theorem Flow.potential [FiniteDimensional ℂ X] (h : Flow B R e u)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) (w : Window B b)
    (hf : Control B R (flux u)) (hp : Datum B.base R p)
    (hs : Primitive B.base e (fields u b) p) :
    ∃ Q, Control B R Q ∧ Potential B R e u Q ∧
      ∀ᶠ z in (B.base.space X).l, Q (z.1,b z.1) z.2 = p z.1 z.2 := by
  obtain ⟨g,hg,ht,hb⟩ := w.primitive hf he hen
  let Q := fun (z : α × ℝ) (x : X) => g z x + p z.1 x
  have hQ : Control B R Q := hg.add (.base hp)
  have hz : ∀ᶠ z in (B.base.space X).l, Q (z.1,b z.1) z.2 = p z.1 z.2 :=
    hb.mono fun _ h' => by simp only [Q,h',zero_add]
  have hT : Time B Q (flux u) := (ht.add (Time.static p)).point fun _ _ => add_zero _
  have hd := (hT.spatial hQ.reg hf.reg he).eq
    (dg := fun z x => velocity e u z x .p) (h.polarization.value hf.reg)
  have h₀ := (hd.sub (h.time .p)).point (dg := fun _ _ => 0) fun _ _ => sub_self _
  have hx : ∀ᶠ z in (B.base.space X).l, Jets.D e (Q (z.1,b z.1)) z.2 - u (z.1,b z.1) z.2 .p = 0 := by
    filter_upwards [Scale.uniform_near hz,hs] with z h₁ h₂
    have heq : Q (z.1,b z.1) =ᶠ[𝓝 z.2] p z.1 := h₁
    exact sub_eq_zero.mpr ((Jets.D_congr e heq).self_of_nhds.trans h₂)
  have h' := Time.final h₀ w.mem hx
  exact ⟨Q,hQ,⟨hQ.reg,hT,(hQ.reg.space e).eq (h'.mono fun _ hi => sub_eq_zero.mp hi)⟩,hz⟩

end
end Tidal.LocalWave
