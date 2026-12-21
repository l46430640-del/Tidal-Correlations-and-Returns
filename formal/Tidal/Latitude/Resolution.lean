import Tidal.Latitude.Rate

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {r T Θ : ℕ → ℝ} {b γ : ℝ}

def Precise (a : Train) (r : ℕ → ℝ) :=
  ∀ b < (2:ℝ), ∀ᶠ i in atTop, |r i-q a.r i| ≤ exp (-(b*a.T i))

theorem Precise.accurate (h : Precise a r) : Accurate a r :=
  ⟨1,one_pos,h 1 one_lt_two⟩

theorem Precise.resolution (h : Precise a r) (ha : Controlled a C) (hg : γ < 1) :
    ∀ᶠ i in atTop, ∀ m n : ℕ, 0 < m → 0 < n →
      (m:ℝ) ≤ exp (γ*a.T i) → (n:ℝ) ≤ exp (γ*a.T i) →
      SameSide (r i) (q a.r i) (m/n) := by
  obtain ⟨A,hA⟩ := Sharp.separation hg C
  filter_upwards [h (1+γ) (by linarith),a.diverges.eventually (eventually_ge_atTop A)]
    with i hi ht m n hm hn hl hu
  exact Sharp.sides (hi.trans_lt (hA _ _ _ _ ha ht hm hn hl hu))

theorem Precise.level (h : Precise a r) (ha : Controlled a C) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ i in atTop, SameSide (r i) (q a.r i) (n:ℝ) := by
  have ht := tendsto_exp_atTop.comp (a.diverges.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
  filter_upwards [h.resolution ha (by norm_num : (1:ℝ)/2<1),ht.eventually (eventually_ge_atTop (n:ℝ))]
    with i hi he
  simpa using hi n 1 hn Nat.one_pos he (le_trans (Nat.cast_le.mpr (show 1 ≤ n from hn)) he)

/-- Pass from the rate relative to the earlier endpoint to every
fixed exponent below two, measured at the central zero. -/
theorem exponential (ha : Controlled a C)
    (hw : ∀ᶠ i in atTop, Window a i (T i) C)
    (hf : ∀ s : Scale ℕ, ↑s.u ≤ (atTop : Filter ℕ) → Start s a C →
      Sharp.Fast s (Sharp.rate s (fun _ => a) id T) (fun i => r i-q a.r i)) :
    Precise a r := by
  intro b hb
  apply ultra
  intro u hu
  have ht := a.diverges.mono_left hu
  have e : Start (slow ht) a C := ⟨.of_forall fun _ => ha,by
    simpa only [one_mul] using! ht.eventually (Selection.log_dominated 2 1),slow_time ht⟩
  have hr := hf _ hu e
  filter_upwards [hr.estimate,hw.filter_mono hu,ht.eventually (Selection.log_dominated 2 (8/(2-b))),
    ht.eventually (Selection.log_dominated 5 (512*C/(2-b)))] with i hi hh hk hc
  apply hi.trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hb)] at hk hc
  apply exp_le_exp.mpr
  change -(2*(min (a.T i) (a.o.T (T i))-|a.o.s (T i)|-log (a.T i)^2)) ≤ _
  rcases min_choice (a.T i) (a.o.T (T i)) with h|h <;> rw [h]
  · linarith only [hk,hh.close,mul_pos (sub_pos.mpr hb) (zero_lt_two.trans_le (ha.late.sizes i).1)]
  linarith only [hk,hc,hh.close,(abs_le.mp hh.area).1]

/-- The exponential rate applies on the entire axis portion of the
central window. Its choice can vary with the index of the sweep. -/
theorem precise (ha : Controlled a C)
    (hw : ∀ᶠ i in atTop, Window a i (T i) C)
    (hp : ∀ᶠ i in atTop, sense a i (T i) (Θ i)) :
    Precise a (fun i => reading a (T i) (Θ i)) := by
  apply exponential ha hw
  intro s hu e
  obtain ⟨x,m⟩ := e.base
  exact polar_fast e m (hw.filter_mono hu) (hp.filter_mono hu)

end
end Tidal.Latitude
