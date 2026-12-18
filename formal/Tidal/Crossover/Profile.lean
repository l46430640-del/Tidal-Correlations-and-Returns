import Tidal.Crossover.Weight

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {a r : ℕ} {F : Word r → ℝ} {δ : ℝ}

variable {j b : ℕ} {η : ℝ}

theorem enough_tail (u : Trial) (ha : a ≤ u.N) (he : 0 < η)
    (hp : u.holes ≤ min δ (η*δ)*u.N) (ht : δ*u.N ≤ (u.N-a:ℕ)) :
    (suffix u a).holes ≤ η*(suffix u a).N := by
  have hb := (hp.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))).trans ht
  rw [Trial.holes,Nat.cast_sub ha] at hb
  rw [suffix_holes u (Nat.cast_le (α := ℝ) |>.mp (by linarith only [hb]))]
  have hl := hp.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  exact hl.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left ht he.le))

theorem suffix_estimate (hδ : tol j ≤ δ) (hη : 0 < η) (hr : r ≤ j)
    (hb : b ≤ δ*a) (hs : r ≤ δ*a) (u : Trial)
    (hh : u.holes ≤ min δ (η*δ)*u.N) (hf : ∀ w, |F w| ≤ 1)
    (h : b ≤ u.N-a → (suffix u a).holes ≤ η*(suffix u a).N → Fair j (suffix u a)) :
    |payoff u F-prior u a F-weight a u.N*product F| ≤ 4*δ := by
  have hd := (tol_pos j).trans_le hδ
  have hn := (Finset.card_le_card u.left).trans_eq (Finset.card_range _)
  have hm : u.starts r ≤ u.N := (Nat.sub_le ..).trans hn
  rw [payoff_split]
  rcases le_or_gt u.N a with ha|ha
  · rw [weight,weight,Nat.sub_eq_zero_of_le ha,Nat.sub_eq_zero_of_le (hm.trans ha)]
    simpa using (show 0 ≤ 4*δ by positivity)
  have ha' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha.le) hd.le
  have hu := starts_loss u ha.le hd hs
    (hh.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _)))
  apply corrected_weight hm ((Nat.zero_le a).trans_lt ha) hd hu (payoff_bound _ hf)
    (product_bound hf)
  intro hl
  have hv := h (Nat.cast_le.mp ((hb.trans ha').trans hl)) (enough_tail u ha.le hη hh hl)
  exact ((hv.words r hr).2.2 F hf).trans hδ

variable {x : ℝ} {Y : ℝ → ℝ} {D : Set ℝ}

/-- Simultaneously for every record length and every bounded
statistic, even if both deletions and statistic are decided last.
Only words starting among the first k matched pairs are exempt. -/
theorem Track.profile (h : Track x Y D) (r : ℕ) (hd : 0 < δ) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ u : Trial,
      u.p = (x,Y ε) → 0 < u.N → u.holes ≤ η*u.N →
      ∀ F : Word r → ℝ, (∀ w, |F w| ≤ 1) →
        |payoff u F-prior u (depth x ε) F-2*ramp (horizon ε) u.N*product F| ≤ δ := by
  let d := δ/5
  have hp : 0 < d := by unfold d; positivity
  obtain ⟨j,hj,hr⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hp).and
    (eventually_ge_atTop r)).exists
  obtain ⟨η,hη,B,hB,hb⟩ := h.blocks j
  have hl := nhdsWithin_mono 0 h.positive
  have hk := (depth_top x).mono_left hl
  refine ⟨min d (η*d),by positivity,?_⟩
  filter_upwards [hb,hk.eventually ((span_small hB.le).eventually_le_const hp),
    hk.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp hk).eventually (eventually_ge_atTop (r/d)),
    (horizon_top.mono_left hl).eventually (eventually_ge_atTop 0),
    (Metric.tendsto_nhds.mp h.base.ratio _ hp).filter_mono hl]
    with ε hf ht hu hv ha hg u he hn hm F hF
  rw [Real.dist_eq] at hg
  have hd : 0 < (depth x ε:ℝ) := by positivity
  have hs : (r:ℝ) ≤ d*depth x ε := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hv
  have hw := suffix_estimate (j := j) hj hη hr ((div_le_iff₀ hd).mp ht) hs u hm hF
    (fun h₁ h₂ => hf _ h₁ (by simp only [suffix,he]) h₂)
  rw [weight_ramp _ hn] at hw
  refine (abs_sub_le _ (2*ramp (depth x ε) u.N*product F) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hq := (ramp_move hu ha hn).trans (div_le_div_of_nonneg_right hg.le zero_le_two)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hq zero_le_two) (product_bound hF)
    (abs_nonneg _) (by positivity)
  linarith only [hw,hq,hh,show 5*d = δ by unfold d; ring]

end
end Tidal.Crossover
