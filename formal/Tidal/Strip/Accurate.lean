import Tidal.Strip.Window

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {a b : α → ℝ} {γ : ℝ} {u : α → X → ℂ}
variable {s : Scale α} {v w u' v' : α → X → ℂ}

/-- Exponential agreement on one real analytic slice. -/
structure Accurate (s : Scale α) (R : Submodule ℝ X) (b : α → ℝ) (u v : α → X → ℂ) : Prop where
  data : Datum s R (fun i x => u i x - v i x)
  rapid : Rapid s b (fun i x => u i x - v i x)

namespace Accurate

theorem of_eq (he : ∀ᶠ z in (s.space X).l, u z.1 z.2 = v z.1 z.2) :
    Accurate s R b u v := by
  have hz : ∀ᶠ z in (s.space X).l, 0 = u z.1 z.2 - v z.1 z.2 :=
    he.mono fun _ h => (sub_eq_zero.mpr h).symm
  have hd : Datum s R (fun i x => u i x - v i x) := (Datum.const (s := s) (R := R) (c := 0) rfl).congr hz
  exact ⟨hd,hd.tame.diff,(Tiny.zero _ _).congr hz⟩

theorem congr (h : Accurate s R b u v)
    (he : ∀ᶠ z in (s.space X).l, u z.1 z.2 - v z.1 z.2 = u' z.1 z.2 - v' z.1 z.2) :
    Accurate s R b u' v' :=
  ⟨h.data.congr he,h.rapid.congr he⟩

theorem point (h : Accurate s R b u v) (he : ∀ i x, u i x - v i x = u' i x - v' i x) :
    Accurate s R b u' v' := h.congr (.of_forall fun _ => he _ _)

theorem symm (h : Accurate s R b u v) : Accurate s R b v u := by
  constructor
  · exact h.data.neg.congr (.of_forall fun _ => neg_sub _ _)
  · exact h.rapid.neg.congr (.of_forall fun _ => neg_sub _ _)

theorem trans (h : Accurate s R b u v) (k : Accurate s R b v w) (hl : Late s b) :
    Accurate s R b u w := by
  constructor
  · exact (h.data.add k.data).congr (.of_forall fun _ => sub_add_sub_cancel _ _ _)
  · exact (h.rapid.add k.rapid hl).congr (.of_forall fun _ => sub_add_sub_cancel _ _ _)

theorem datum (h : Accurate s R b u v) (hv : Datum s R v) : Datum s R u :=
  (h.data.add hv).congr (.of_forall fun _ => sub_add_cancel _ _)

theorem lift (h : Accurate B.base R b u v) (hb : Window B b) :
    Fast B R (fun z x => u z.1 x - v z.1 x) := hb.extend h.data h.rapid

theorem slice (h : Fast B R (fun z x => f z x - g z x))
    (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Accurate B.base R a (fun i => f (i,a i)) (fun i => g (i,a i)) :=
  ⟨(h.at_time ha).1,(h.at_time ha).2⟩

end Accurate

end
end Tidal.Strip
