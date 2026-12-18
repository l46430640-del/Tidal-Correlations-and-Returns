import Tidal.Motion.Parameter

open Set Filter Topology Real
namespace Tidal.Motion
noncomputable section
open Tidal.Frame Particle Tidal.Vacuum Weaver
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {T U : ℝ → ℝ} {f g : ℝ → E} {r : ℝ}

/-- Parameter changes on the future ray, including incomplete records. -/
structure Clock (c : ℝ → ℝ) : Prop where
  zero : c 0 = 0
  strict : StrictMonoOn c (Ici 0)
  regular : ∀ t > 0, ∃ d > 0, HasDerivAt c d t

namespace Along
variable (p : Along F T f)
include p

theorem any (h : Tendsto T atTop atTop) (hr : T 0 ≤ r) :
    0 ≤ atTime T r ∧ T (atTime T r) = r := by
  obtain ⟨a,ha,hh⟩ := ((eventually_ge_atTop 0).and (h.eventually (eventually_ge_atTop r))).exists
  exact p.right ha ⟨hr,hh⟩

theorem rate (h : Tendsto T atTop atTop) (hr : T 0 < r) :
    ∃ d > 0, HasDerivAt (atTime T) d r := by
  obtain ⟨a,ha,hh⟩ := ((eventually_ge_atTop 0).and (h.eventually (eventually_gt_atTop r))).exists
  have hc : ContinuousAt (atTime T) r :=
    (p.inverse ha ⟨hr.le,hh.le⟩).continuousAt (Icc_mem_nhds hr hh)
  obtain ⟨d,hd,hT,_⟩ := p _ (p.any h hr.le).1
  exact ⟨_,inv_pos.mpr hd,HasDerivAt.of_local_left_inverse hc hT hd.ne'
    ((lt_mem_nhds hr).mono fun _ he => (p.any h he.le).2)⟩

theorem clock (q : Along F U g) (h : Tendsto U atTop atTop) (hz : T 0 = U 0) :
    Clock (atTime U ∘ T) ∧ ∀ t ≥ 0, U ((atTime U ∘ T) t) = T t := by
  have ht (t) (ht : 0 ≤ t) := q.any h (hz.ge.trans
    (p.strict.monotoneOn (mem_Ici.mpr le_rfl) ht ht))
  refine ⟨⟨?_,?_,?_⟩,fun t h => (ht t h).2⟩
  · rw [Function.comp_apply,hz,q.left le_rfl]
  · intro a ha b hb hab
    apply (q.strict.lt_iff_lt (ht a ha).1 (ht b hb).1).mp
    rw [(ht a ha).2,(ht b hb).2]
    exact p.strict ha hb hab
  intro t ht
  obtain ⟨d,hd,hT,_⟩ := p _ ht.le
  obtain ⟨e,he,hU⟩ := q.rate h (hz.ge.trans_lt (p.strict (mem_Ici.mpr le_rfl) ht.le ht))
  exact ⟨_,mul_pos he hd,hU.comp _ hT⟩

end Along

theorem Clock.nonneg {c : ℝ → ℝ} (p : Clock c) (hr : 0 ≤ r) : 0 ≤ c r :=
  p.zero.ge.trans (p.strict.monotoneOn (mem_Ici.mpr le_rfl) hr hr)

theorem Clock.cofinal {c : ℝ → ℝ} (p : Clock c) (hu : StrictMonoOn U (Ici 0))
    (he : ∀ t ≥ 0, U (c t) = T t) (ht : Tendsto T atTop atTop) : Tendsto c atTop atTop := by
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [eventually_ge_atTop 0,ht.eventually (eventually_ge_atTop (U (max 0 x)))] with t h h'
  exact (le_max_right _ _).trans ((hu.le_iff_le (le_max_left 0 x) (p.nonneg h)).mp
    (h'.trans_eq (he t h).symm))

theorem translate (p : Along F T f) (q : Along F U g) (h : Tendsto U atTop atTop)
    (k : Tendsto T atTop atTop) (hz : T 0 = U 0) :
    Set.BijOn (atTime U ∘ T) (Ici 0) (Ici 0) := by
  obtain ⟨hp,he⟩ := p.clock q h hz
  obtain ⟨hq,hh⟩ := q.clock p k hz.symm
  refine ⟨fun _ ha => hp.nonneg ha, hp.strict.injOn,fun t ht => ?_⟩
  refine ⟨_,hq.nonneg ht, q.strict.injOn (hp.nonneg (hq.nonneg ht)) ht ?_⟩
  rw [he _ (hq.nonneg ht),hh t ht]

end
end Tidal.Motion
