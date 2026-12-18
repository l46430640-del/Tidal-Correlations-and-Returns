import Tidal.Science.Amplification

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open scoped Classical
open Guard (Reports)

variable {A C x y : ℝ} {g : Weaver.Metric} {b : Logbook A C x} {c : Logbook A C y}

namespace Risk

theorem level_limit (a : ℝ) :
    Tendsto (fun s => 1+a*margin s) atTop (𝓝 1) := by
  simpa only [mul_zero,add_zero] using (small.const_mul a).const_add 1

theorem level_top (a : ℝ) : Tendsto (level a) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop 0,(level_limit a).eventually_const_lt zero_lt_one,
    (level_limit a).eventually_le_const one_lt_two] with s hs h₁ h₂
  exact div_le_div_of_nonneg_left hs h₁ h₂

private theorem scaled {d L : ℝ} {P : ℝ → ℝ}
    (ht : Tendsto (fun s => s^d*P s) atTop (𝓝 L)) (a : ℝ) :
    Tendsto (fun s => s^d*P (level a s)) atTop (𝓝 L) := by
  have hh := ((level_limit a).rpow_const (p := d) (.inl one_ne_zero)).mul (ht.comp (level_top a))
  rw [one_rpow,one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,(level_limit a).eventually_const_lt zero_lt_one]
    with s hs h₁
  change (1+a*margin s)^d*((s/(1+a*margin s))^d*P _) = _
  rw [← mul_assoc,← mul_rpow h₁.le (div_pos hs h₁).le,mul_div_cancel₀ _ h₁.ne']

private theorem monotone {P Q R S : ℕ → Prop}
    (hp : ∀ i, P i → Q i) (hr : ∀ i, R i → S i) (n : ℕ) :
    together P R n ≤ together Q S n := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  split_ifs <;> grind

/-- Take a sufficiently long record at each threshold s, then let s grow.
Uniform even in two separately varying fractional precision budgets. -/
def Law (g : Weaver.Metric) (b : Logbook A C x) (c : Logbook A C y) (d L : ℝ) :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ n in atTop,
    ∀ (f : Axes b) (k : Axes c) r t D E, Valid r → Valid t →
    |s^d*together (event g f r D s) (event g k t E s) n - L| < ε

theorem transfer (p : Actual g b) (q : Actual g c) {d L : ℝ} {P : ℝ → ℝ}
    (hf : ∀ s > 1, Tendsto (together (b.above s) (c.above s)) atTop (𝓝 (P s)))
    (ht : Tendsto (fun s => s^d*P s) atTop (𝓝 L)) :
    Law g b c d L := by
  intro ε hε
  filter_upwards [bracket p,bracket q,eventually_gt_atTop 0,
    (level_top (-30)).eventually (eventually_gt_atTop 1),
    (level_top 100).eventually (eventually_gt_atTop 1),
    (scaled ht (-30)).eventually_const_lt (sub_lt_self L hε),
    (scaled ht 100).eventually_lt_const (lt_add_of_pos_right L hε)]
    with s hs ht' hu hl hh h₁ h₂
  let lo {z : ℝ} (a : Logbook A C z) (i : ℕ) :=
    a.above (level (-30) s) i ∧ ∀ (f : Axes a) r D, Valid r → event g f r D s i
  let hi {z : ℝ} (a : Logbook A C z) (i : ℕ) :=
    a.above (level 100 s) i ∨ ∃ (f : Axes a) (r : ℕ → ℝ) (D : ℕ → Reports), Valid r ∧ event g f r D s i
  have ha : Tendsto (together (lo b) (lo c)) atTop (𝓝 (P (level (-30) s))) :=
    replace_together
      (hs.mono fun _ h => and_iff_left_of_imp fun h' f r D hr => (h f r D hr).1 h')
      (ht'.mono fun _ h => and_iff_left_of_imp fun h' f r D hr => (h f r D hr).1 h') (hf _ hl)
  have hb : Tendsto (together (hi b) (hi c)) atTop (𝓝 (P (level 100 s))) :=
    replace_together
      (hs.mono fun _ h => or_iff_left_of_imp fun ⟨f,r,D,hr,h'⟩ => (h f r D hr).2 h')
      (ht'.mono fun _ h => or_iff_left_of_imp fun ⟨f,r,D,hr,h'⟩ => (h f r D hr).2 h') (hf _ hh)
  filter_upwards [(ha.const_mul (s^d)).eventually_const_lt h₁,
    (hb.const_mul (s^d)).eventually_lt_const h₂] with n hn hn' f k r t D E hr ht''
  have hm := rpow_pos_of_pos hu d
  have h₃ : together (lo b) (lo c) n ≤ together (event g f r D s) (event g k t E s) n :=
    monotone (fun _ h => h.2 f r D hr) (fun _ h => h.2 k t E ht'') _
  have h₄ : together (event g f r D s) (event g k t E s) n ≤ together (hi b) (hi c) n :=
    monotone (fun _ h => .inr ⟨f,r,D,hr,h⟩) (fun _ h => .inr ⟨k,t,E,ht'',h⟩) _
  rw [abs_lt]
  constructor <;> linarith only [hn,hn',mul_le_mul_of_nonneg_left h₃ hm.le,
    mul_le_mul_of_nonneg_left h₄ hm.le]

/-- The relative comparison with the tail itself, uniform in both
budgets and in whether algebraic identities are enforced at each mark. -/
def Relative (g : Weaver.Metric) (b : Logbook A C x) (c : Logbook A C y) (P : ℝ → ℝ) :=
  ∀ ε > 0, ∀ᶠ s in atTop, ∀ᶠ n in atTop,
    ∀ (f : Axes b) (k : Axes c) r t D E, Valid r → Valid t →
    |together (event g f r D s) (event g k t E s) n / P s - 1| < ε

theorem Law.relative {d L : ℝ} {P : ℝ → ℝ}
    (h : Law g b c d L) (hL : 0 < L)
    (ht : Tendsto (fun s => s^d*P s) atTop (𝓝 L)) :
    Relative g b c P := by
  intro ε hε
  let δ := min (L/2) (ε*L/4)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0,h δ hδ,Metric.tendsto_nhds.mp ht δ hδ]
    with s hs hv ht'
  rw [Real.dist_eq,abs_sub_comm] at ht'
  have he : L/2 < s^d*P s := by
    linarith only [(le_abs_self _).trans_lt ht',show δ ≤ L/2 from min_le_left ..]
  have hp := (half_pos hL).trans he
  filter_upwards [hv] with n hn f k r t D E hr ht''
  rw [← mul_div_mul_left _ _ (rpow_pos_of_pos hs d).ne',div_sub_one hp.ne',
    abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  exact (abs_sub_le _ L _).trans_lt ((add_lt_add (hn f k r t D E hr ht'') ht').trans_le
    (by linarith only [mul_lt_mul_of_pos_left he hε,show δ ≤ ε*L/4 from min_le_right ..]))

end Risk

theorem Marginal.risk (m : Marginal b) (p : Actual g b) :
    Risk.Law g b b (1/3) Ranks.coefficient :=
  Risk.transfer p p m.excursions Ranks.one_third

theorem Accord.risk (m : Accord b c) (p : Actual g b) (q : Actual g c) :
    Risk.Law g b c (1/3) Ranks.coefficient :=
  Risk.transfer p q m.excursions Ranks.one_third

theorem Separated.risk (m : Separated b c) (p : Actual g b) (q : Actual g c) :
    Risk.Law g b c (2/3) (Ranks.coefficient^2) :=
  Risk.transfer p q (P := fun s => Ranks.tail s^2) m.excursions Ranks.two_thirds

end
end Tidal.Letter
