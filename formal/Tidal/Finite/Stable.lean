import Tidal.Finite.Pose
import Tidal.Finite.Open

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Flux State Selection
open scoped Classical

/-! Uniformity includes the endpoints of the angular band and all
speeds in the *closed* unit interval. No bound on rapidity is needed. -/

variable {ι : Type} {u : Ultrafilter ι} {a : ι → Train} {b : Train}
variable {C δ : ℝ}

theorem Nearby.verified (m : Nearby u a b) (e : Controlled b C) {j : ℕ}
    (hv : Verified b j δ) (h : Strict b j δ) : ∀ᶠ i in u, Verified (a i) j δ ∧ Strict (a i) j δ := by
  have hx := m.center e j
  have h0 (i : ι) : 0 ≤ beginAt (a i) j := (m.nonneg i _).trans (left (a i) j).1
  have h1 : ∀ᶠ i in u, ∀ θ, δ ≤ |sin θ| →
      endTest (origin (a i) j) (pose (a i).o (crest (a i) j) θ).h := by
    refine all_real fun θ => Ultrafilter.eventually_imp.mpr fun he => ?_
    obtain ⟨z,hs,hc⟩ := Finite.angles u θ
    have hp := m.polar (m.peaks j) (.of_forall fun i =>
      (m.nonneg i _).trans (Pulse.top (a i) j).1.1.le) hs hc
    exact hx.endTest hp.h (hv.right z (ge_of_tendsto hs.abs he))
  have h2 : ∀ᶠ i in u, j ≠ 0 → ∀ θ, δ ≤ |sin θ| →
      (origin (a i) j).y (pose (a i).o (beginAt (a i) j) θ).h < 0 := by
    refine Ultrafilter.eventually_imp.mpr fun hj =>
      all_real fun θ => Ultrafilter.eventually_imp.mpr fun he => ?_
    obtain ⟨z,hs,hc⟩ := Finite.angles u θ
    have hp := m.polar (m.beginnings j) (.of_forall h0) hs hc
    exact (hx.coord hp.h).eventually_lt_const (hv.left hj.exists.choose_spec z
      (ge_of_tendsto hs.abs he))
  have h3 : ∀ᶠ i in u, ∀ t θ v, t ∈ Pulse.arc (a i) j → δ ≤ |sin θ| → |v| ≤ 1 →
      check (origin (a i) j) (pose (a i).o t θ) v ∧ Apart (origin (a i) j) (pose (a i).o t θ) := by
    refine all_real fun t => all_real fun θ => all_real fun v =>
      Ultrafilter.eventually_imp.mpr fun ht => Ultrafilter.eventually_imp.mpr fun ha =>
      Ultrafilter.eventually_imp.mpr fun hw => ?_
    obtain ⟨s,hs,hl⟩ := window (m.beginnings j) (m.peaks j) ht
    obtain ⟨z,hz,hc⟩ := Finite.angles u θ
    obtain ⟨w,hw',he⟩ := extract (hw.mono fun _ hi => abs_le.mp hi)
    have hp := m.polar hl (ht.mono fun i hi => (h0 i).trans hi.1) hz hc
    have hu := ge_of_tendsto hz.abs ha
    exact stable hx hp he (h s z hs hu) (hv.point s z w hs hu (abs_le.mpr hw'))
  filter_upwards [h1,h2,h3] with i ha hb hc
  exact ⟨⟨ha,hb,fun t θ v ht hθ hv => (hc t θ v ht hθ hv).1⟩,
    fun t θ ht hθ => (hc t θ 0 ht hθ (by norm_num)).2⟩

/-- A single area slice can serve as the end of observation for all
nearby data and all launches. -/
def levelAt (b : Train) (J : ℕ) := b.o.T (crest b J+1/2)

theorem Nearby.reach (m : Nearby u a b) (J : ℕ) :
    ∀ᶠ i in u, ∃ t ∈ Ioo (crest (a i) J) (crest b J+1), (a i).o.T t = levelAt b J := by
  have hl := (b.starts J).trans (Pulse.top b J).1.1.le
  have hn : 0 ≤ crest b J+1 := m.first.ge.trans (hl.trans (lt_add_one _).le)
  have ht (i : ι) := (m.nonneg i J).trans (Pulse.top (a i) J).1.1.le
  have hx : Tendsto (fun i => (a i).o.T (crest (a i) J)) u (𝓝 (b.o.T (crest b J))) :=
    tendsto_pi_nhds.mp (m.chart_lim (m.peaks J) (.of_forall ht)) 0
  have hy : Tendsto (fun i => (a i).o.T (crest b J+1)) u (𝓝 (b.o.T (crest b J+1))) :=
    tendsto_pi_nhds.mp (m.chart_lim tendsto_const_nhds (.of_forall fun _ => hn)) 0
  have h₁ : b.o.T (crest b J) < levelAt b J :=
    b.o.T_strict hl (show b.o.a ≤ _ by linarith) (by linarith)
  have h₂ : levelAt b J < b.o.T (crest b J+1) :=
    b.o.T_strict (show b.o.a ≤ _ by linarith) (hl.trans (lt_add_one _).le) (by linarith)
  filter_upwards [hx.eventually_lt_const h₁,hy.eventually_const_lt h₂,
    (m.peaks J).eventually_lt_const (lt_add_one _)] with i hi hj hk
  have hc : ContinuousOn (a i).o.T (Icc (crest (a i) J) (crest b J+1)) :=
    fun _ hw => ((a i).o.dT ((m.start i).le.trans ((ht i).trans hw.1))).continuousAt.continuousWithinAt
  exact intermediate_value_Ioo hk.le hc ⟨hi,hj⟩

structure Tube (b a : Train) (δ : ℝ) (J : ℕ) : Prop where
  speed : SpeedOn a.o (crest b J+1)
  reach : ∃ t ∈ Ioo (crest a J) (crest b J+1), a.o.T t = levelAt b J
  tests : ∀ j ≤ J, Verified a j δ ∧ Strict a j δ
  stops : ∀ j ≤ J, 1/2 < a.r j ↔ 1/2 < b.r j
  bits : ∀ j ≤ J, Flux.cutLevel < a.r j ↔ Flux.cutLevel < b.r j

theorem Nearby.tube (m : Nearby u a b) (e : Controlled b C) (J : ℕ)
    (hv : ∀ j, Verified b j δ) (h : ∀ j, Strict b j δ) :
    ∀ᶠ i in u, Tube b (a i) δ J := by
  have hs : ∀ᶠ i in u, ∀ j ∈ Iic J, (Verified (a i) j δ ∧ Strict (a i) j δ) ∧
      (1/2 < (a i).r j ↔ 1/2 < b.r j) ∧ (Flux.cutLevel < (a i).r j ↔ Flux.cutLevel < b.r j) := by
    rw [eventually_all_finite (finite_Iic J)]
    exact fun j _ => (m.verified e (hv j) (h j)).and ((m.center e j).half.and (m.center e j).level)
  filter_upwards [m.bounded e.tail (crest b J+1),m.reach J,hs] with i hi hj hk
  exact ⟨hi,hj,fun j h => (hk j h).1,fun j h => (hk j h).2.1,fun j h => (hk j h).2.2⟩

end
end Tidal.Finite
