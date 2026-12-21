import Tidal.Belt.Depth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Belt
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Instant Flux Residue Optics
open scoped Classical Filter
variable {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity} {t u C κ c : ℝ} {i : ℕ}

def radius (a : Train) (i : ℕ) (κ : ℝ) := Xi (a.T i+κ)*a.v i/(512*a.H i)

theorem shift (a : Train) (κ : ℝ) : ∀ᶠ i in atTop,
    4 < a.T i ∧ 4*|κ| ≤ a.T i ∧ 1 < a.T i+κ ∧
    Xi (a.T i+κ) ≤ 8*Xi (a.T i) ∧ log (a.T i) ≤ 2*log (a.T i+κ) := by
  filter_upwards [a.diverges.eventually (eventually_gt_atTop 4),
    a.diverges.eventually (eventually_ge_atTop (4*|κ|))] with i h1 h2
  have hh : a.T i/2 ≤ a.T i+κ := by linarith only [h1,h2,neg_le_abs κ]
  have he := compare_area h1 hh (by linarith only [h1,h2,le_abs_self κ])
  have hs : a.T i ≤ (a.T i+κ)^2 := by nlinarith only [hh,h1]
  have hm := log_le_log (by linarith : 0 < a.T i) hs
  rw [log_pow,Nat.cast_ofNat] at hm
  exact ⟨h1,h2,by linarith only [h1,hh],he,hm⟩

theorem interior (ha : Controlled a C) (κ : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ arc a i, |a.o.s t| ≤ radius a i κ → Central a i t C := by
  filter_upwards [ready ha,shift a κ] with i hi hs t ht hh
  rw [radius,le_div_iff₀ (mul_pos (by norm_num) ((a.vpos i).trans (a.vlt i)))] at hh
  exact ⟨hi,ht,by linarith only [hh,mul_le_mul_of_nonneg_right hs.2.2.2.1 (a.vpos i).le]⟩

theorem growing (ha : Controlled a C) (κ : ℝ) :
    ∃ b > 0, ∀ᶠ i in atTop, b*(a.T i+κ)/log (a.T i+κ)^5 ≤ radius a i κ := by
  have hc : 0 < C := by
    linarith only [ha.late.energy 0,mul_pos (zero_lt_two.trans_le (ha.late.sizes 0).1)
      ((a.vpos 0).trans (a.vlt 0))]
  refine ⟨1/(131072*C),by positivity,?_⟩
  filter_upwards [shift a κ] with i hs
  have hu : 0 < a.T i+κ := zero_lt_one.trans hs.2.2.1
  have hl := log_pos hs.2.2.1
  have hh := ((ha.tail.rough _ (a.starts i)).crossing (a.chain i).left).velocity
  rw [Flux.chart_h (a.starts i)] at hh
  change a.H i ≤ 32*C*log (a.T i)^3*a.v i at hh
  have hx := pow_le_pow_left₀ (log_nonneg (show 1 ≤ a.T i by linarith [hs.1])) hs.2.2.2.2 3
  have he : a.H i ≤ 256*C*log (a.T i+κ)^3*a.v i := by
    linarith only [hh,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hc.le) (a.vpos i).le]
  have hv := (a.vpos i).trans (a.vlt i)
  rw [radius,Xi]
  field_simp
  linarith only [he]

theorem covers (ha : Controlled a C) (κ : ℝ) :
    ∀ᶠ i in atTop, max (log (a.T i)^2) (log (a.T i+κ)^2) ≤ radius a i κ := by
  obtain ⟨b,hb,he⟩ := growing ha κ
  have ht := tendsto_atTop_add_const_right atTop κ a.diverges
  filter_upwards [he,shift a κ,ht.eventually (Selection.log_dominated 7 (4/b))]
    with i hi hs h
  have hl := log_pos hs.2.2.1
  have hm := pow_le_pow_left₀ (log_nonneg (show 1 ≤ a.T i by linarith [hs.1])) hs.2.2.2.2 2
  apply le_trans _ hi
  apply le_trans (b := 4*log (a.T i+κ)^2)
  · exact max_le (by linarith only [hm]) (by linarith only [sq_nonneg (log (a.T i+κ))])
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add]
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_comm (a.T i+κ)] at h
  exact h

end
end Tidal.Belt
