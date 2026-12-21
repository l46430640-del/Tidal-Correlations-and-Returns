import Tidal.Strip.Local
import Tidal.Bounds.Final

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α : Type*} {s : Scale α} {S : α → Set ℝ} {A a b : α → ℝ}

/-- Uniformity over all times in a possibly unbounded interval. The
spatial radius depends only on the initial index, never on time. -/
def timeFilter (s : Scale α) (S : α → Set ℝ) : Filter (α × ℝ) where
  sets := {U | ∀ᶠ i in s.l, ∀ t ∈ S i, (i,t) ∈ U}
  univ_sets := .of_forall fun _ _ _ => mem_univ _
  sets_of_superset := fun h hs => (Filter.Eventually.mono h fun _ hi t ht => hs (hi t ht))
  inter_sets := fun h k => (Filter.Eventually.mono (Filter.Eventually.and h k)
    fun _ hi t ht => ⟨hi.1 t ht,hi.2 t ht⟩)

theorem time_fst (s : Scale α) (S : α → Set ℝ) :
    Tendsto Prod.fst (timeFilter s S) s.l := by
  intro U hU
  show ∀ᶠ i in s.l, ∀ t ∈ S i, i ∈ U
  exact Filter.Eventually.mono hU fun _ hi _ _ => hi

def clock (s : Scale α) (S : α → Set ℝ) : Scale (α × ℝ) where
  l := timeFilter s S
  log z := s.log z.1
  top := s.top.comp (time_fst s S)

theorem during {Q : α × ℝ → Prop} :
    (∀ᶠ z in (clock s S).l, Q z) ↔ ∀ᶠ i in s.l, ∀ t ∈ S i, Q (i,t) := Iff.rfl

theorem base_over (s : Scale α) (S : α → Set ℝ) : Over s (clock s S) Prod.fst :=
  ⟨time_fst _ _,fun _ => rfl⟩

theorem time_late (h : Late s A) (hs : ∀ᶠ i in s.l, ∀ t ∈ S i, A i ≤ t) :
    Late (clock s S) Prod.snd := by
  have h' := h.pull (base_over s S)
  have he : ∀ᶠ z in (clock s S).l, A z.1 ≤ z.2 := during.mpr hs
  exact ⟨tendsto_atTop_mono' _ he h'.top,fun ε hε =>
    ((h'.slow ε hε).and he).mono fun _ hi =>
      hi.1.trans (mul_le_mul_of_nonneg_left hi.2 hε.le)⟩

structure Band (α : Type*) where
  base : Scale α
  times : α → Set ℝ
  intervals : ∀ᶠ i in base.l, Nonempty (Disk.Segment (times i))
  late : Late (clock base times) Prod.snd

namespace Band

def ray (h : Late s A) : Band α where
  base := s
  times i := Ici (A i)
  intervals := .of_forall fun i => ⟨Disk.Segment.ray (A i)⟩
  late := time_late h (.of_forall fun _ _ ht => ht)

def finite (h : Late s A) (hab : ∀ᶠ i in s.l, A i ≤ b i) : Band α where
  base := s
  times i := Icc (A i) (b i)
  intervals := hab.mono fun _ hi => ⟨Disk.Segment.finite hi⟩
  late := time_late h (.of_forall fun _ _ ht => ht.1)

abbrev scale (B : Band α) := clock B.base B.times

theorem fst (B : Band α) : Over B.base B.scale Prod.fst := base_over _ _

theorem at_time {B : Band α} (ha : ∀ᶠ i in B.base.l, a i ∈ B.times i) :
    Over B.scale B.base (fun i => (i,a i)) := by
  refine ⟨fun U hU => ?_,fun _ => rfl⟩
  have h := during.mp (show ∀ᶠ z in B.scale.l, z ∈ U from hU)
  show ∀ᶠ i in B.base.l, (i,a i) ∈ U
  exact Filter.Eventually.mono (h.and ha) fun _ hi => hi.1 _ hi.2

theorem on_time (B : Band α) : ∀ᶠ z in B.scale.l, z.2 ∈ B.times z.1 :=
  during.mpr (.of_forall fun _ _ ht => ht)

end Band

end
end Tidal.Strip
