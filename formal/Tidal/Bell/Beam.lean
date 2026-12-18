import Tidal.Bell.Fixed
import Tidal.Finite.Pose

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open Turn Particle Tidal.Frame Letter
open scoped Classical

/-- Varying the expansion at a fixed initial label and velocity. -/
structure Beam (u : Flux.Base) (C : ℝ) (S : Set ℝ) (p : ℝ) (v : Velocity) where
  book : ∀ l : S, Logbook (u 0) C (Selection.record u l)
  launch : ∀ l, Selection.Launch (book l).a (Selection.datum u l)
  angle : ∀ l, (book l).θ 0 = p
  velocity : ∀ l, (book l).start = v

namespace Beam
variable {C p : ℝ} {u : Flux.Base} {v : Velocity} {S : Set ℝ} (b : Beam u C S p v)

theorem angle_cont {s : ℝ} (hs : 0 ≤ s) : Continuous fun l : S => (b.book l).θ s := by
  simp_rw [fun l => at_time (b.launch l) (b.angle l) (b.velocity l) hs]
  exact (continuous_apply 0).comp (((Liouville.Joint.continuous 0 hs).comp
    ((seed_cont u p v).comp continuous_subtype_val)).snd.snd)

variable {ι : Type} {f : Ultrafilter ι} {l : ι → S} {m : S}
  {t : ι → ℝ} {s : ℝ}

theorem nearby (hl : Tendsto l f (𝓝 m)) :
    Tidal.Finite.Nearby f (fun i => (b.book (l i)).a) (b.book m).a := by
  refine ⟨fun i => (b.launch _).start,fun i => (b.launch _).zero,
    (b.launch _).start,(b.launch _).zero,?_⟩
  simp only [fun a => (b.launch a).chart_zero]
  exact ((datum_cont u).comp continuous_subtype_val).continuousAt.tendsto.comp hl

theorem reach (hl : Tendsto l f (𝓝 m)) (ht : Tendsto t f (𝓝 s)) (ha : ∀ i, 0 ≤ t i) :
    Tendsto (fun i => Data.budget (b.book (l i)).a.o (t i)) f
      (𝓝 (Data.budget (b.book m).a.o s)) := by
  have hh := tendsto_pi_nhds.mp ((b.nearby hl).chart_lim ht (.of_forall ha)) 0
  exact (show Continuous Data.reach by unfold Data.reach; fun_prop).continuousAt.tendsto.comp hh

theorem angle_lim (hl : Tendsto l f (𝓝 m)) (ht : Tendsto t f (𝓝 s)) (ha : ∀ i, 0 ≤ t i) :
    Tendsto (fun i => (b.book (l i)).θ (t i)) f (𝓝 ((b.book m).θ s)) := by
  have hs := ge_of_tendsto ht (.of_forall ha)
  have he := (b.reach hl ht ha).sub (b.reach hl tendsto_const_nhds (fun _ => hs))
  rw [sub_self] at he
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  have hh := (b.angle_cont hs).continuousAt.tendsto.comp hl
  have hv := (he.norm.add (tendsto_iff_norm_sub_tendsto_zero.mp hh))
  rw [norm_zero,zero_add] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
    (fun _ => norm_nonneg _) fun i => ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((b.book (l i)).θ s) _).trans
    (add_le_add_left ?_ _)
  simp only [Real.norm_eq_abs]
  have he := (b.launch (l i)).start
  rcases le_total s (t i) with h|h
  · rw [abs_sub_comm (Data.budget _ (t i))]
    exact ((b.book _).path (he.le.trans hs) h).trans (le_abs_self _)
  rw [abs_sub_comm ((b.book (l i)).θ (t i))]
  exact ((b.book _).path (he.le.trans (ha i)) h).trans (le_abs_self _)

end Beam

end
end Tidal.Bell
