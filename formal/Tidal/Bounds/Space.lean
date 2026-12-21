import Tidal.Bounds.Algebra

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {X : Type*} [NormedAddCommGroup X]

namespace Scale

/-- Adding small analytic variables. Every eventual bound is uniform on
a ball whose inverse radius costs only a fixed power of the scale. -/
def disks (s : Scale α) (X : Type*) [NormedAddCommGroup X] : Filter (α × X) where
  sets := {U | ∃ k : ℝ, ∀ᶠ i in s.l, ∀ x : X, ‖x‖ < s.size k i → (i,x) ∈ U}
  univ_sets := ⟨0, .of_forall fun _ _ _ => mem_univ _⟩
  sets_of_superset := by
    rintro U V ⟨k,hk⟩ h
    exact ⟨k,hk.mono fun _ hi x hx => h (hi x hx)⟩
  inter_sets := by
    rintro U V ⟨k,hk⟩ ⟨n,hn⟩
    refine ⟨min k n,?_⟩
    filter_upwards [hk,hn,s.nonneg] with i hi hj hl x hx
    exact ⟨hi x (hx.trans_le (mono hl (min_le_left _ _))),
      hj x (hx.trans_le (mono hl (min_le_right _ _)))⟩

theorem disks_fst (s : Scale α) (X : Type*) [NormedAddCommGroup X] :
    Tendsto Prod.fst (s.disks X) s.l :=
  fun _ h => ⟨0, Filter.Eventually.mono h fun _ hi _ _ => hi⟩

def space (s : Scale α) (X : Type*) [NormedAddCommGroup X] : Scale (α × X) where
  l := s.disks X
  log := fun p => s.log p.1
  top := s.top.comp (s.disks_fst X)

theorem uniform {Q : α × X → Prop} :
    (∀ᶠ p in (s.space X).l, Q p) ↔
    ∃ k, ∀ᶠ i in s.l, ∀ x, ‖x‖ < s.size k i → Q (i,x) := Iff.rfl

theorem fst (s : Scale α) (X : Type*) [NormedAddCommGroup X] :
    Over s (s.space X) Prod.fst := ⟨s.disks_fst X,fun _ => rfl⟩

theorem center (s : Scale α) (X : Type*) [NormedAddCommGroup X] :
    Over (s.space X) s (fun i => (i,(0:X))) := by
  refine ⟨tendsto_def.mpr ?_,fun _ => rfl⟩
  intro U hU
  obtain ⟨k,hk⟩ := uniform.mp (show ∀ᶠ z in (s.space X).l, z ∈ U from hU)
  exact hk.mono fun i hi => hi _ (by rw [norm_zero]; exact s.pos k _)

theorem small (s : Scale α) (X : Type*) [NormedAddCommGroup X] (k : ℝ) :
    ∀ᶠ p in (s.space X).l, ‖p.2‖ < s.size k p.1 :=
  uniform.mpr ⟨k,.of_forall fun _ _ h => h⟩

theorem lift {Q : α → Prop} (X : Type*) [NormedAddCommGroup X]
    (h : ∀ᶠ i in s.l, Q i) : ∀ᶠ p in (s.space X).l, Q p.1 :=
  (s.fst X).tends.eventually h

theorem zero_mem {Q : α × X → Prop} (h : ∀ᶠ z in (s.space X).l, Q z) :
    ∀ᶠ i in s.l, Q (i,0) := (s.center X).tends.eventually h

theorem uniform_near {Q : α × X → Prop} (h : ∀ᶠ z in (s.space X).l, Q z) :
    ∀ᶠ p in (s.space X).l, ∀ᶠ z in 𝓝 p.2, Q (p.1,z) := by
  obtain ⟨k,hk⟩ := uniform.mp h
  refine uniform.mpr ⟨k, ?_⟩
  filter_upwards [hk] with i hi x hx
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hx)] with z hz
  exact hi _ (mem_ball_zero_iff.mp hz)

theorem comp {Y : Type*} [NormedAddCommGroup Y] {f : α → X → Y}
    (h : ∀ᶠ p in (s.space X).l, ‖f p.1 p.2‖ ≤ ‖p.2‖) :
    Over (s.space Y) (s.space X) (fun p => (p.1,f p.1 p.2)) := by
  refine ⟨tendsto_def.mpr ?_,fun _ => rfl⟩
  intro U hU
  obtain ⟨k,hk⟩ := uniform.mp (show ∀ᶠ z in (s.space Y).l, z ∈ U from hU)
  exact Filter.Eventually.mono ((lift X hk).and (h.and (s.small X k))) fun p hp =>
    hp.1 _ (hp.2.1.trans_lt hp.2.2)

end Scale

theorem Over.space {p : β → α} (h : Over s t p) (X : Type*) [NormedAddCommGroup X] :
    Over (s.space X) (t.space X) (fun z => (p z.1,z.2)) := by
  refine ⟨tendsto_def.mpr ?_,fun z => h.log z.1⟩
  intro U hU
  obtain ⟨k,hk⟩ := Scale.uniform.mp (show ∀ᶠ z in (s.space X).l, z ∈ U from hU)
  refine (Scale.uniform (s := t) (X := X) (Q := fun z => (p z.1,z.2) ∈ U)).mpr ⟨k,?_⟩
  filter_upwards [h.tends.eventually hk] with i hi x hx
  exact hi x (by rwa [h.size] at hx)

end
end Tidal.Bounds
