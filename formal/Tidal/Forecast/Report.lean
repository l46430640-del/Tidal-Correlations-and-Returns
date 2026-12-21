import Tidal.Forecast.Accuracy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Forecast
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Particle
open Transits Spectral
open scoped Classical
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {x C A B K δ t u ε y m : ℝ}
    {i k : ℕ} {J : ℕ → ℕ}

/-- The sensor can be changed at every step. The last option covers
a reading of the normalized complex speciality index. -/
def Report (a : Train) (γ : ℝ → ℝ) (i : ℕ) (ε y : ℝ) :=
  ∃ t ∈ strip a γ i,
    let r := body a γ t
    (passage r ∧ ∃ p : ℝ, |p-(-(S r).re)| ≤ ε*(-(S r).re) ∧ y = Tube.phaseP p) ∨
    (finish r ∧ ∃ p : ℝ, |p-(S r).re| ≤ ε*(S r).re ∧ y = Tube.phaseE p) ∨
    (∃ V : Velocity, V.unit ∧
      |y-(Spectral.ratio (Boost.rest r (lapse a.o t (γ t)) V)-1)| ≤ ε) ∨
    |y-(Letter.Tilt.spread (S r)-1)| ≤ ε

theorem cost (ht : 10 ≤ u) (hm : m+(K+1)*log u ≤ 2*u) :
    margin K u ≤ exp (-m)/10 := by
  have hl := log_le_log (by norm_num : (0:ℝ)<10) ht
  rw [show exp (-m)/10 = exp (-m-log 10) by rw [exp_sub,exp_log (by norm_num : (0:ℝ)<10)]]
  exact exp_le_exp.mpr (by linarith)

theorem Band.correct (h : Band a γ i u K) (hx : x ∈ Ioo (0:ℝ) 1) (he : q a.r i = 1+x)
    (hl : ε ≤ 1/10) (hp : 0 ≤ ε) (hc : margin K u ≤ ε/10)
    (hr : Report a γ i ε y) : |y-x| ≤ 3/2*ε := by
  obtain ⟨t,ht,hh⟩ := hr
  have hg := mul_le_of_le_one_right (show 0 ≤ 3/2*ε by positivity) hx.2.le
  have hb {v : ℝ} (hv : |v-q a.r i| ≤ margin K u) (hy : |y-(v-1)| ≤ ε) :
      |y-x| ≤ 3/2*ε := by
    rw [he] at hv
    apply (abs_sub_le y (v-1) x).trans
    rw [sub_sub]
    linarith only [hv,hy,hp,hc]
  rcases hh with ⟨hs,p,hh,rfl⟩|⟨hs,p,hh,rfl⟩|⟨V,hV,hm⟩|hm
  · have hv := (h.real _ ht (.inl hs)).trans hc
    rw [discrepancy,if_pos hs,he] at hv
    apply le_trans (Tube.phaseP_error hx hp hl _ hh) hg
    rwa [Tube.P,neg_sub_neg,abs_sub_comm]
  · have hv := (h.real _ ht (.inr hs)).trans hc
    have hf : ¬ passage (body a γ t) := fun ha => (zero_lt_one.trans hs.2).not_gt ha.2
    rw [discrepancy,if_neg hf,if_pos hs,he] at hv
    exact (Tube.phaseE_error hx hp hl hv hh).trans hg
  · exact hb (h.ratio _ ht V hV).2 hm
  let V : Velocity := ⟨1,0,0,0⟩
  have hv : V.unit := by norm_num [Velocity.unit,V]
  obtain ⟨h₁,h₂⟩ := h.ratio _ ht V hv
  rw [h₁] at hm
  exact hb h₂ hm

end
end Tidal.Forecast
