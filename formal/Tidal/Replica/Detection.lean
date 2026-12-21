import Tidal.Replica.Maxima
import Tidal.Passage.Summit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}
open Passage Shadow
variable {z : Train} {i : ℕ}

namespace Normal
variable (h : Normal s r x)
include h

theorem label :
    ∀ᶠ t in atTop, ∀ᶠ T in 𝓝 (r.clock t),
      length s x T = exp (r.F/2)*U r.o (r.time T) (r.angle x) := by
  filter_upwards [h.local_copy] with t ht
  filter_upwards [ht] with T hT
  have he := hT.1.length
  rwa [Reference.site,Reference.right hT.2.le] at he

theorem detects :
    ∀ᶠ t in atTop, IsLocalMax (length s x) (r.clock t) ↔
      IsLocalMax (fun t => U r.o t (r.angle x)) t := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp h
  have hg' : ∀ᶠ t in atTop, ∀ᶠ u in 𝓝 t, Copy s r u x :=
    (eventually_gt_atTop b).mono fun _ ht => (le_mem_nhds ht).mono fun _ hv => hb _ hv
  filter_upwards [h.label,hg',eventually_gt_atTop r.o.a] with t ht hg ha
  have hc : Copy s r t x := hg.self_of_nhds
  have he : length s x (r.clock t) = _ := hc.length
  constructor
  · intro hm
    have hm' := (Reference.clock_diff ha.le).continuousAt.eventually hm
    filter_upwards [hm',hg] with u hu h'
    change length s x (r.clock u) ≤ length s x (r.clock t) at hu
    rw [he,show length s x (r.clock u) = _ from h'.length] at hu
    exact le_of_mul_le_mul_left hu (exp_pos _)
  intro hm
  have hh : Tendsto r.time (𝓝 (r.clock t)) (𝓝 t) := by
    simpa only [Reference.left ha.le] using (r.continuous_time.tendsto (r.clock t))
  filter_upwards [ht,hh.eventually hm] with T hT hv
  change length s x T ≤ _
  rw [hT,he]
  exact mul_le_mul_of_nonneg_left hv (exp_pos _).le

theorem triggers (hr : z.o = r.o) (ha : sin (r.angle x) ≠ 0) :
    ∀ᶠ t in atTop, IsLocalMax (length s x) (r.clock t) ↔
      ∃ i, Peak z i t (r.angle x) := by
  filter_upwards [h.detects,all_peaks z ha] with t ht hh
  rw [ht,← hr]; exact hh

theorem nondegenerate (hr : z.o = r.o) :
    ∀ᶠ t in atTop, ∀ i, Peak z i t (r.angle x) → crest s (r.clock t) x := by
  filter_upwards [h.label,h.detects,eventually_gt_atTop r.o.a] with t ht hd ha i hp
  have hv := hp.strict
  rw [hr] at hv
  obtain ⟨hm,h₁,h₂,h₃⟩ := hv
  have hf : ∀ᶠ u in 𝓝 t, DifferentiableAt ℝ (fun u => U r.o u (r.angle x)) u :=
    (le_mem_nhds ha : ∀ᶠ u in 𝓝 t, r.o.a ≤ u).mono fun _ hu =>
      (du hu _).differentiableAt
  obtain ⟨hu,he⟩ := Reference.pullback ha hf ht h₁ h₂
  exact ⟨hd.mpr (.of_forall hm),hu,_,div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (exp_pos _) h₃) (sq_pos_of_pos (r.o.npos ha.le)),he⟩

theorem every (ha : sin (r.angle x) ≠ 0) :
    ∀ᶠ T in atTop, IsLocalMax (length s x) T → crest s T x ∧
      ∀ e, Gauge.Ortho e → Optics.electric (s.rest (T,x) e) <
        Optics.magnetic (s.rest (T,x) e) := by
  obtain ⟨z,hr⟩ := arrangement r.o
  filter_upwards [eventually_ge_atTop (r.clock r.o.a),r.time_late.eventually h,
    r.time_late.eventually (h.triggers hr ha),r.time_late.eventually (h.nondegenerate hr)]
    with T ht hc hd hn hm
  have he := Reference.right ht
  obtain ⟨i,hp⟩ := hd.mp (he.symm ▸ hm)
  have hh := hp.middle
  rw [hr] at hh
  rw [← he]
  exact ⟨hn _ hp,fun _ ho => hc.magnetic ha hh ho⟩

end Normal

end
end Tidal.Replica
