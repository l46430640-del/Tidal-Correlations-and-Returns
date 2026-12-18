import Tidal.Finite.Times
import Tidal.Finite.Limits
import Tidal.Finite.Levels

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Flux State Selection
open scoped Classical

variable {ι : Type} {u : Ultrafilter ι} {a : ι → Train} {b : Train}

theorem angles (u : Ultrafilter ι) (θ : ι → ℝ) :
    ∃ x, Tendsto (fun i => sin (θ i)) u (𝓝 (sin x)) ∧
      Tendsto (fun i => cos (θ i)) u (𝓝 (cos x)) := by
  choose m hm using fun i => (existsUnique_sub_zsmul_mem_Ico
    (show (0:ℝ) < 2*π by positivity) (θ i) 0).exists
  obtain ⟨x,_,h⟩ := extract (u := u) (.of_forall fun i => Ico_subset_Icc_self (hm i))
  exact ⟨x,((continuous_sin.tendsto x).comp h).congr' (.of_forall fun i =>
    sin_periodic.sub_zsmul_eq _),((continuous_cos.tendsto x).comp h).congr' (.of_forall fun i =>
      cos_periodic.sub_zsmul_eq _)⟩

namespace Nearby
variable (m : Nearby u a b) {t θ : ι → ℝ} {s z : ℝ} {C : ℝ}
include m

theorem radial (ht : Tendsto t u (𝓝 s)) (h : ∀ᶠ i in u, 0 ≤ t i) :
    Tendsto (fun i => (a i).o.R (t i)) u (𝓝 (b.o.R s)) ∧
    Tendsto (fun i => (a i).o.n (t i)) u (𝓝 (b.o.n s)) ∧
    Tendsto (fun i => (a i).o.h (t i)) u (𝓝 (b.o.h s)) := by
  have hc := m.chart_lim ht h
  have h0 := m.first.le.trans (ge_of_tendsto ht h)
  rw [← b.o.area_eq h0,← chart_n h0,← chart_h h0]
  exact ⟨(tendsto_pi_nhds.mp hc 0).neg.rexp.congr'
    (h.mono fun i hi => (a i).o.area_eq ((m.start i).le.trans hi)),
    ((cont_n.tendsto _).comp hc).congr' (h.mono fun i hi => chart_n ((m.start i).le.trans hi)),
    ((cont_h.tendsto _).comp hc).congr' (h.mono fun i hi => chart_h ((m.start i).le.trans hi))⟩

theorem polar (ht : Tendsto t u (𝓝 s)) (h : ∀ᶠ i in u, 0 ≤ t i)
    (hs : Tendsto (fun i => sin (θ i)) u (𝓝 (sin z)))
    (hc : Tendsto (fun i => cos (θ i)) u (𝓝 (cos z))) :
    Limit u (fun i => pose (a i).o (t i) (θ i)) (pose b.o s z) := by
  obtain ⟨hr,hn,hH⟩ := m.radial ht h
  have ha := m.chart_lim ht h
  have hφ : Tendsto (fun i => (a i).o.φ (t i)) u (𝓝 (b.o.φ s)) := by
    conv_rhs => rw [← exp_log (b.o.φpos (m.first.le.trans (ge_of_tendsto ht h)))]
    exact (tendsto_pi_nhds.mp ha 4).rexp.congr'
      (h.mono fun i hi => exp_log ((a i).o.φpos ((m.start i).le.trans hi)))
  have he : Tendsto (fun i => (a i).o.s (t i)) u (𝓝 (b.o.s s)) := tendsto_pi_nhds.mp ha 1
  have hf := (continuous_sinh.tendsto _).comp he
  have hg := (continuous_cosh.tendsto _).comp he
  have hd := hg.sub (hc.mul hf)
  exact ⟨hn,hH,hφ.sqrt,tendsto_pi_nhds.mp ha 2,hr.mul hf,hr.mul hg,
    (hf.sub (hc.mul hg)).div hd (cone_pos _ _).ne',hs.div hd (cone_pos _ _).ne'⟩

theorem bounded (e : Tail b.o C) (B : ℝ) : ∀ᶠ i in u, SpeedOn (a i).o B := by
  unfold SpeedOn
  refine all_real fun t => Ultrafilter.eventually_imp.mpr fun ht => ?_
  have h := ht.mono fun i hi => show t i ∈ Icc 0 B from ⟨(m.start i).ge.trans hi.1,hi.2⟩
  obtain ⟨s,hs,he⟩ := extract h
  have ha := h.mono fun _ hi => hi.1
  obtain ⟨hr,hn,_⟩ := m.radial he ha
  have hl := tendsto_pi_nhds.mp (m.chart_lim he ha) 0
  exact (hr.eventually_lt (hn.mul (hl.div_const 2).neg.rexp)
    (e.strict (m.first.le.trans hs.1))).mono fun _ hi => hi.le

theorem center (e : Controlled b C) (j : ℕ) :
    CoreLimit u (fun i => origin (a i) j) (origin b j) := by
  have ht := m.returns j
  have ha := Eventually.of_forall (f := (u : Filter ι)) fun i => m.nonneg i j
  have hc := m.chart_lim ht ha
  refine ⟨(m.radial ht ha).2.2,tendsto_pi_nhds.mp hc 2,?_,valid e j⟩
  simpa only [origin,Function.comp_def,read_chart] using (cont_r.tendsto _).comp hc

end Nearby

end
end Tidal.Finite
