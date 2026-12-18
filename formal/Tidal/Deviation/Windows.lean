import Tidal.Deviation.Median

open Set Filter Topology Real
namespace Tidal.Deviation
noncomputable section
open BianchiIX MeasureTheory Entropy
open scoped ENNReal Classical

/-! A local test may be evaluated again on the survivors themselves.
The displacement estimate charges at most k starts per missing symbol,
regardless of where the matching was cut. -/

abbrev Window := (ℕ → Pair) → ℝ
def atPair (W : Window) (p : Pair) := W (fun i => moves i i p)
def onList (W : Window) (p : Pair) (f g : ℕ → ℕ) (i : ℕ) :=
  W (fun r => moves (f (i+r)) (g (i+r)) p)
def listSum (W : Window) (p : Pair) (f g : ℕ → ℕ) (m : ℕ) :=
  ∑ i ∈ Finset.range m, onList W p f g i

structure Local (W : Window) (k : ℕ) : Prop where
  bound : ∀ s, |W s| ≤ 1
  length : ∀ s t : ℕ → Pair, (∀ i < k, s i = t i) → W s = W t

variable {p : Pair} {f g : ℕ → ℕ} {k m N : ℕ} {s t : Finset ℕ} {W : Window}

theorem Local.start (h : Local W k) (hf : StrictMono f) (hg : StrictMono g)
    (p : Pair) (i : ℕ) :
    |onList W p f g i-sample (atPair W) f g p i| ≤
      2*((offset f (i+k)-offset f i)+(offset g (i+k)-offset g i)) := by
  have hl := sub_nonneg.mpr (offset_mono hf (Nat.le_add_right i k))
  have hr := sub_nonneg.mpr (offset_mono hg (Nat.le_add_right i k))
  by_cases he : f (i+k) = f i+k ∧ g (i+k) = g i+k
  · have hh : onList W p f g i = sample (atPair W) f g p i := by
      apply h.length
      intro r hr
      rw [moves_add,contiguous hf he.1 hr.le,contiguous hg he.2 hr.le]
    rw [hh,sub_self,abs_zero]
    positivity
  have hu : |onList W p f g i| ≤ 1 := h.bound _
  have hv : |sample (atPair W) f g p i| ≤ 1 := h.bound _
  apply (abs_sub ..).trans
  rcases not_and_or.mp he with hh|hh
  · linarith only [hu,hv,charge hf hh,hr]
  linarith only [hu,hv,charge hg hh,hl]

theorem displacement (hs : s ⊆ Finset.range N) (k : ℕ) :
    ∑ i ∈ Finset.range s.card, (offset (indices N s) (i+k)-offset (indices N s) i) ≤
      k*((N:ℝ)-s.card) := by
  let F := offset (indices N s)
  have he := Finset.sum_range_add F k s.card
  rw [add_comm k s.card,Finset.sum_range_add F s.card k] at he
  have hv (i : ℕ) : F (s.card+i) = N-(s.card:ℝ) := by
    simp [F,offset,indices]
  have hb : ∑ i ∈ Finset.range k, F i ≥ 0 :=
    Finset.sum_nonneg (fun i _ => offset_nonneg (inc hs) _)
  simp_rw [hv,Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_comm k] at he
  rw [Finset.sum_sub_distrib]
  change (∑ i ∈ Finset.range s.card, F (i+k)) - _ ≤ _
  linarith only [he,hb]

theorem Local.loss (h : Local W k) (hs : s ⊆ Finset.range N) (ht : t ⊆ Finset.range N)
    (he : s.card = t.card) (p : Pair) :
    |listSum W p (indices N s) (indices N t) s.card - matched (atPair W) p N s t| ≤
      4*k*((N:ℝ)-s.card) := by
  rw [listSum,matched,total,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun i _ => h.start (inc hs) (inc ht) p i)).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have hv := displacement ht k
  rw [← he] at hv
  linarith only [displacement hs k,hv]

def RobustList (W : Window) (p : Pair) :=
  ∀ s t, Matching s t → Tendsto
    (fun N => listSum W p (indices N (s N)) (indices N (t N)) (s N).card / (s N).card)
    atTop (𝓝 0)

theorem Matching.ratio {s t : ℕ → Finset ℕ} (h : Matching s t) :
    Tendsto (fun N : ℕ => ((N:ℝ)-(s N).card)/(s N).card) atTop (𝓝 0) := by
  have hv := h.few.div (h.few.const_sub 1) (by norm_num : (1:ℝ)-0 ≠ 0)
  rw [zero_div] at hv
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  have hn' : (N:ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply,one_sub_div hn',sub_sub_cancel,div_div_div_cancel_right₀ hn']

theorem Local.robust (h : Local W k) (he : Test (atPair W)) :
    ∀ᵐ p ∂area, RobustList W p := by
  filter_upwards [he.robust] with p hp s t hs
  let D (N : ℕ) := listSum W p (indices N (s N)) (indices N (t N)) (s N).card -
    matched (atPair W) p N (s N) (t N)
  have hl : Tendsto (fun N => D N/(s N).card) atTop (𝓝 0) := by
    have ht := hs.ratio.const_mul (4*(k:ℝ))
    rw [mul_zero] at ht
    refine squeeze_zero_norm (fun N => ?_) ht
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (show (0:ℝ) ≤ (s N).card by positivity),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.loss (hs.left N) (hs.right N) (hs.equi N) p) (by positivity)
  simpa only [D,← add_div,sub_add_cancel,zero_add] using hl.add (hp s t hs)

end
end Tidal.Deviation
