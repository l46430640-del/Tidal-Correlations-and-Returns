import Tidal.Science.StripLaw

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y A C A' C' a η : ℝ} {s t : Ranks.Alignment} {w : ℕ → ℝ}
variable (b : Logbook A C x) (c : Logbook A' C' y)

/-- Evaluate a tolerance w after order-preserving deletions. -/
def decision (s t : Ranks.Alignment) (w : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if |crosscheck b c (indices N (s N) i) (indices N (t N) i)| ≤ w i then 1 else 0

def accepted (s t : Ranks.Alignment) (w : ℕ → ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range (s N).card, decision b c s t w N i)/(s N).card

theorem decay :
    Tendsto (fun i => 11/30*exp (-Watch.decimal i)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,mul_zero] using
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Watch.decimal_precision.top)).const_mul (11/30)

namespace PairData
variable (p : PairData x y)
include p

theorem enters (hs : Matching s t) (hw : Tendsto w atTop (𝓝 η)) (ha : η < 2*log 2*a) :
    ∀ᶠ i in atTop, ∀ N, decision b c s t w N i ≤
      Strip.test a (b.rank (indices N (s N) i),c.rank (indices N (t N) i)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (test_bound b c p.continuous.valid.1)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (decay.eventually_lt_const (show 0 < 2*log 2*a-η by linarith))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop m,
    hw.eventually_lt_const (show η < (η+2*log 2*a)/2 by linarith)] with i hi hj ht N
  have hu := (inc (hs.left N)).id_le i
  unfold decision Strip.test
  dsimp only
  split
  next he =>
    rw [if_pos]
    refine le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0:ℝ) < 8) (log_pos one_lt_two))
    exact (hM _ (hi.trans hu) _).trans (by linarith only [hm _ (hj.trans hu),he,ha,ht])
  split <;> norm_num

/-- For a fixed absolute tolerance η the asymptotic fraction of
false matches is at most η/log 2. Arbitrary sublinear deletions
and converging variable tolerances are allowed. -/
theorem false_matches (hs : Matching s t) (hw : Tendsto w atTop (𝓝 η)) (hη : 0 ≤ η)
    {u : ℝ} (hu : η/log 2 < u) :
    ∀ᶠ N in atTop, accepted b c s t w N < u := by
  let a := (η/log 2+u)/4
  have hp := log_pos one_lt_two
  have ha : η < 2*log 2*a := by
    rw [show 2*log 2*a = 2*a*log 2 by ring,← div_lt_iff₀ hp]
    unfold a
    linarith
  have hd : 0 ≤ a := le_of_mul_le_mul_left
    (show 2*log 2*0 ≤ 2*log 2*a by linarith only [ha,hη]) (by positivity)
  have hg := Strip.limit p b c hs a
  obtain ⟨m,hm⟩ := eventually_atTop.1 (p.enters b c hs hw ha)
  have hl := hg.add ((Ranks.number hs).const_div_atTop (m*(2*1)))
  rw [add_zero] at hl
  have h := (Strip.law hd).trans_lt (show 2*a < u by unfold a; linarith)
  filter_upwards [hl.eventually_lt_const h] with N hN
  simp only [Ranks.mean,Ranks.average,Ranks.sample,Fin.val_zero,Nat.add_zero] at hN
  rw [← add_div] at hN
  apply lt_of_le_of_lt _ hN
  refine div_le_div_of_nonneg_right (Ranks.finite_cost zero_le_one ?_ ?_ (fun _ hi =>
    hm _ hi N) _) (Nat.cast_nonneg _)
  · intro i; unfold decision; split <;> norm_num
  intro i; unfold Strip.test; split <;> norm_num

theorem vanishing (hs : Matching s t) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (accepted b c s t w) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun u hu => .of_forall fun n => hu.trans_le ?_,fun u hu =>
    p.false_matches b c hs hw le_rfl (by rwa [zero_div])⟩
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun i _ => by unfold decision; split <;> norm_num

end PairData

theorem true_matches (d : Logbook A' C' x) (hx : Point x) (hs : Matching s s)
    (hw : ∀ᶠ i in atTop, 1/(10:ℝ)^(i+1) ≤ w i) :
    Tendsto (accepted b d s s w) atTop (𝓝 1) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((synchronous b d hx).and hw)
  have hh (N i : ℕ) (hi : m ≤ i) : 1 ≤ decision b d s s w N i := by
    have hu := (inc (hs.left N)).id_le i
    have hd := (hm _ (hi.trans hu)).1.2
    have hc : 1/(10:ℝ)^(indices N (s N) i+1) ≤ 1/10^(i+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hu 1)
    rw [decision,if_pos (hd.le.trans (hc.trans (hm i hi).2))]
  have hn := Ranks.number hs
  have ht := (hn.const_div_atTop (m*(2*1))).const_sub 1
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [hn.eventually (eventually_gt_atTop 0)] with N hN
    have hh' := Ranks.finite_cost (f := fun _ => 1) zero_le_one (by simp)
      (by intro i; unfold decision; split <;> norm_num) (hh N) (s N).card
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at hh'
    rw [accepted,one_sub_div hN.ne',div_le_div_iff_of_pos_right hN]
    linarith
  refine .of_forall fun N => div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _i ∈ Finset.range (s N).card, (1:ℝ) :=
      Finset.sum_le_sum fun _ _ => by unfold decision; split <;> norm_num
    _ = _ := by simp

theorem contrast (p : PairData x y) (d : Logbook A' C' x) (hs : Matching s t) :
    let e := fun i : ℕ => 1/(10:ℝ)^(i+1)
    Tendsto (accepted b d s s e) atTop (𝓝 1) ∧
    Tendsto (accepted b c s t e) atTop (𝓝 0) := by
  refine ⟨true_matches b d p.continuous.valid.1 ⟨hs.left,hs.left,fun _ => rfl,hs.few⟩
    (.of_forall fun _ => le_rfl),p.vanishing b c hs ?_⟩
  exact (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Watch.decimal_precision.top)).congr
    Watch.decimal_radius

end
end Tidal.Letter
