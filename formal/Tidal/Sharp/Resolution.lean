import Tidal.Sharp.Interval
import Tidal.Sharp.Diophantine

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

open Particle

/-- All four readings have the same exponent. The threshold is uniform in
the point on either cut, the orbit and the unbounded family of boosts. -/
theorem uniform (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ K > 0, ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      ∀ V : Velocity, V.unit →
      let ω := ratio (Boost.rest w.pose (lapse w.a.o w.t w.θ) V)
      |ω-w.q|+|ω-Shadow.q w.a.r w.j|+|position (origin w.a w.j) w.pose|+
        |discrepancy w.pose w.q| ≤ exp (K*log (w.a.T w.j)-2*earlier w) := by
  obtain ⟨K,hK,A,h⟩ := polynomial C hd
  refine ⟨K,hK,A,fun w hw he V hv => ?_⟩
  dsimp only
  rw [(recovery (r := w.pose) (pose_valid (active w.arc) _) (lapse_pos (active w.arc) _) hv he).1]
  exact (le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans (h w hw he).2

theorem accuracy (C : ℝ) {δ b : ℝ} (hd : 0 < δ) (_hb : 1 ≤ b) (hb' : b < 2) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      ∀ V : Velocity, V.unit →
      let ω := ratio (Boost.rest w.pose (lapse w.a.o w.t w.θ) V)
      |ω-w.q|+|ω-Shadow.q w.a.r w.j|+|position (origin w.a w.j) w.pose|+
        |discrepancy w.pose w.q| ≤ exp (-(b*w.a.T w.j)) := by
  obtain ⟨K,_,A,h⟩ := uniform C hd
  apply scan_late
  have ht := forward (start_top C δ)
  filter_upwards [(start_top C δ).eventually (eventually_ge_atTop A),scan_window C hd,
    ht.eventually (Selection.log_dominated 1 (2*K/(2-b))),
    ht.eventually (Selection.log_dominated 5 (512*C/(2-b)))] with w hw hh hk hc he V hv
  apply (h w hw he V hv).trans
  apply exp_le_exp.mpr
  rw [pow_one] at hk
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hb')] at hk hc
  unfold earlier
  unfold current at hk hc
  rcases min_choice (w.a.T w.j) (w.a.o.T w.t) with h₁|h₁ <;> rw [h₁]
  · linarith only [hk,mul_pos (sub_pos.mpr hb')
      (zero_lt_two.trans_le (w.good.late.sizes w.j).1)]
  linarith only [hk,hc,(abs_le.mp (hh he).area).1]

theorem sides {u v z : ℝ} (h : |u-v| < |v-z|) : SameSide u v z := by
  rcases le_total v z with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h
    exact .inl ⟨by linarith [(abs_lt.mp h).2],by linarith [abs_nonneg (u-v)]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
  exact .inr ⟨by linarith [(abs_lt.mp h).1],by linarith [abs_nonneg (u-v)]⟩

theorem resolution (C : ℝ) {δ γ : ℝ} (hd : 0 < δ) (hg : 0 ≤ γ) (hg' : γ < 1) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      ∀ V : Velocity, V.unit → ∀ m n : ℕ, 0 < m → 0 < n →
      (m:ℝ) ≤ exp (γ*w.a.T w.j) → (n:ℝ) ≤ exp (γ*w.a.T w.j) →
      let ω := ratio (Boost.rest w.pose (lapse w.a.o w.t w.θ) V)
      SameSide ω (Shadow.q w.a.r w.j) (m/n) ∧
      SameSide w.q (Shadow.q w.a.r w.j) (m/n) := by
  obtain ⟨A,hA⟩ := accuracy C hd (show 1 ≤ 1+γ by linarith) (by linarith)
  obtain ⟨B,hB⟩ := separation hg' C
  refine ⟨max A B,fun w hw he V hv m n hm hn hm' hn' => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hw
  have hl := hA w ha he V hv
  have ht := hb.trans (w.a.time_mono.monotone (Nat.sub_le w.j 1))
  have hr := hl.trans_lt (hB _ _ _ _ w.good ht hm hn hm' hn')
  have hh := lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _))
    (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hr)
  refine ⟨sides ((le_add_of_nonneg_left (abs_nonneg _)).trans_lt hh),sides ?_⟩
  rw [abs_sub_comm _ w.q] at hh
  exact (abs_sub_le _ _ _).trans_lt hh

end
end Tidal.Sharp
