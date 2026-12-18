import Tidal.Pulse.Uniform

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Flux State Selection
open scoped Classical

/-! Finite experiments include their initial surface. Control the
forward flow jointly in time and starting data, even at time zero. -/

variable {ι : Type} {u : Ultrafilter ι} {a : ι → Train} {b : Train}

theorem extract {t : ι → ℝ} {c d : ℝ} (h : ∀ᶠ i in u, t i ∈ Icc c d) :
    ∃ s ∈ Icc c d, Tendsto t u (𝓝 s) := by
  obtain ⟨s,hs,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map t) (by
    rw [Ultrafilter.coe_map,le_principal_iff]; exact h)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨s,hs,ht⟩

theorem window {t f g : ι → ℝ} {c d : ℝ} (hf : Tendsto f u (𝓝 c)) (hg : Tendsto g u (𝓝 d))
    (h : ∀ᶠ i in u, t i ∈ Icc (f i) (g i)) :
    ∃ s ∈ Icc c d, Tendsto t u (𝓝 s) := by
  obtain ⟨s,_,hs⟩ := extract (t := t) (c := c-1) (d := d+1) (u := u) (by
    filter_upwards [hf.eventually (lt_mem_nhds (sub_one_lt c)),hg.eventually_lt_const
      (lt_add_one d),h] with i hl hr hi using ⟨hl.le.trans hi.1,hi.2.trans hr.le⟩)
  exact ⟨s,⟨le_of_tendsto_of_tendsto hf hs (h.mono fun _ hi => hi.1),
    le_of_tendsto_of_tendsto hs hg (h.mono fun _ hi => hi.2)⟩,hs⟩

theorem flow_lim {x : ι → State} {y : State} {t : ι → ℝ} {s : ℝ}
    (hx : Tendsto x u (𝓝 y)) (ht : Tendsto t u (𝓝 s)) (h : ∀ᶠ i in u, 0 ≤ t i) :
    Tendsto (fun i => Flux.flow (t i) (x i)) u (𝓝 (Flux.flow s y)) := by
  rcases (ge_of_tendsto ht h).eq_or_lt with he|hp
  · subst s
    obtain ⟨r,hr,ε,hε,α,J,hα,hJ⟩ := lifted State.smooth y 0
    have hy := Metric.mem_ball_self hr (x := y)
    have hc := (hJ (y,0) ⟨hy,by dsimp; constructor <;> linarith⟩).continuousAt.tendsto
    rw [flow_zero,← (hα y hy).1]
    refine (hc.comp (hx.prodMk_nhds ht)).congr' ?_
    filter_upwards [hx.eventually (Metric.ball_mem_nhds y hr),ht.eventually_lt_const hε,h]
      with i hi he hn
    have ha : ODE.Arc State.field (x i) (t i) (fun s => α (x i,s)) :=
      ⟨(hα _ hi).1,fun s hs => ((hα _ hi).2.2 s
        ⟨by linarith [hs.1],by linarith [hs.2]⟩).1⟩
    exact ha.unique (Flux.arc _ _) State.smooth (right_mem_Icc.mpr hn)
  obtain ⟨_,hh⟩ := (Flux.regular y hp).2
  exact hh.continuousAt.tendsto.comp (hx.prodMk_nhds ht)

structure Nearby {ι : Type} (u : Ultrafilter ι) (a : ι → Train) (b : Train) : Prop where
  start : ∀ i, (a i).o.a = 0
  zero : ∀ i, (a i).z 0 = 0
  first : b.o.a = 0
  initial : b.z 0 = 0
  data : Tendsto (fun i => chart (a i).o 0) u (𝓝 (chart b.o 0))

namespace Nearby
variable (m : Nearby u a b)
include m

theorem chart_lim {t : ι → ℝ} {s : ℝ} (ht : Tendsto t u (𝓝 s)) (h : ∀ᶠ i in u, 0 ≤ t i) :
    Tendsto (fun i => chart (a i).o (t i)) u (𝓝 (chart b.o s)) := by
  rw [← Flux.path m.first rfl (ge_of_tendsto ht h)]
  exact (flow_lim m.data ht h).congr' (h.mono fun i hi => Flux.path (m.start i) rfl hi)

theorem nonneg (i : ι) (j : ℕ) : 0 ≤ (a i).z j := (m.start i).ge.trans ((a i).starts j)

end Nearby

end
end Tidal.Finite
