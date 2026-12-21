import Tidal.LocalWave.Join
import Tidal.Singular.Terminal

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
variable {v : α × ℝ → X → State} {P Q : α × ℝ → X → ℂ}
variable {p : EndData α X} {γ : ℝ} {h : Margins s R p γ}
  {ha : Late s a} {hb : Late s b}

theorem terminal_model (hs : Terminal h e u Q) : Model h.band R e u Q :=
  ⟨hs.exact,hs.potential,hs.decay.control,hs.inverse.size⟩

theorem terminal_eq (hs : Terminal h e u P)
    (hv : ∀ᶠ z in (h.band.space X).l, u z.1 z.2 = v z.1 z.2)
    (hq : ∀ᶠ z in (h.band.space X).l, P z.1 z.2 = Q z.1 z.2) : Terminal h e v Q := by
  have hm := (terminal_model hs).congr hv hq
  refine ⟨hm.exact,hm.potential,fast_of_congr hs.decay hq,?_,?_,?_⟩
  · intro j
    apply fast_of_congr (hs.error j)
    filter_upwards [hv] with z hz
    rw [hz]
  · apply fast_of_congr hs.blue
    filter_upwards [hv] with z hz
    rw [hz]
  · exact hs.inverse.congr (hv.mono fun _ he => congrArg invn he)

/-- One solution on the entire half-line, with a specified terminal
profile and exponentially accurate data on the first slice. -/
structure Continuation (ha : Late s a) (h : Margins s R p γ) (e : X)
    (r : α → X → State) (u : α × ℝ → X → State) (Q : α × ℝ → X → ℂ) : Prop where
  model : Model (Band.ray ha) R e u Q
  terminal : Terminal h e u Q
  initial : Match s R a (fields u a) r
  order : ∀ᶠ j in s.l, a j ≤ p.start j

namespace Continuation

theorem first_mem (ha : Late s a) :
    ∀ᶠ j in s.l, a j ∈ (Band.ray ha).times j := .of_forall fun j => le_refl (a j)

theorem valid (q : Continuation ha h e r u Q) : Valid s e (fields u a) :=
  q.model.exact.valid (first_mem ha)

theorem extend (q : Continuation hb h e t v Q) (hab : ∀ᶠ j in s.l, a j ≤ b j)
    (hl : Model (Band.finite ha hab) R e u P)
    (hs : ∀ᶠ z in (s.space X).l, fields u b z.1 z.2 = fields v b z.1 z.2)
    (hp : ∀ᶠ z in (s.space X).l, P (z.1,b z.1) z.2 = Q (z.1,b z.1) z.2)
    (hr : Match s R a (fields u a) r) :
    Continuation ha h e r (patch b u v) (patch b P Q) := by
  let c : Cut s a b := ⟨ha,hb,hab⟩
  have ht : ∀ᶠ z in h.band.scale.l, b z.1 ≤ z.2 := by
    filter_upwards [h.band.fst.tends.eventually q.order,h.member] with z hb' hz
    exact hb'.trans hz
  refine ⟨Model.join c hl q.model hs hp,terminal_eq q.terminal ?_ ?_,?_,
    (hab.and q.order).mono fun _ hi => hi.1.trans hi.2⟩
  · filter_upwards [Scale.lift X ht] with z hz
    simp [patch,hz]
  · filter_upwards [Scale.lift X ht] with z hz
    simp [patch,hz]
  · have hm : ∀ᶠ j in s.l, a j ∈ c.left.times j := hab.mono fun _ hj => left_mem_Icc.mpr hj
    have he := ((Band.at_time (B := c.left) hm).space X).tends.eventually
      (c.patch_left (u := u) (v := v) hs)
    exact (Match.of_eq he).symm.trans hr ha

theorem prolong [FiniteDimensional ℂ X] (q : Continuation hb h e t v Q)
    (he : e ∈ R) (hen : ‖e‖ ≤ 1) (hab : ∀ᶠ j in s.l, a j ≤ b j)
    (hw : Window (Band.finite ha hab) b)
    (hx : Exact (Band.finite ha hab) R e u)
    (hi : Control (Band.finite ha hab) R (fun z x => invn (u z x)))
    (hf : Control (Band.finite ha hab) R (flux u))
    (hs : ∀ᶠ z in (s.space X).l, fields u b z.1 z.2 = fields v b z.1 z.2)
    (hr : Match s R a (fields u a) r) :
    ∃ w P, Continuation ha h e r w P := by
  have hp := (q.model.potential.slice (first_mem hb)).congr (hs.mono fun _ h' => h'.symm)
  obtain ⟨P,hP,hq,hb'⟩ := hx.1.potential he hen hw hf
    (q.model.bounded.at_time (first_mem hb)) hp
  exact ⟨_,_,q.extend hab ⟨hx,hq,hP,hi.size⟩ hs hb' hr⟩

end Continuation

end
end Tidal.LocalWave
