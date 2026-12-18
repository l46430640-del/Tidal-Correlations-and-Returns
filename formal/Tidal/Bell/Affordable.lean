import Tidal.Bell.Prices

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open Entropy
open Crossover (m m_top)
open scoped ENNReal Classical
open Letter
open Resolution (count count_gt)
open Cluster (budget)

variable {ε Z c b : ℝ} {a n : ℕ} {p : ℕ → ℝ}

def delay (ε : ℝ) := ⌈m ε/(2*h)⌉₊
def premium (b : ℝ) := b+2*log (20*h)+1

def Affordable (p : ℕ → ℝ) (ε Z : ℝ) (n : ℕ) :=
  ∀ a ≤ n, 2*log (m ε) ≤ a → Z ≤ p a ∨ (10*a ≤ n ∧ 5*(a:ℝ) ≤ 2*m ε)

private theorem speed : 1 < h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]

private theorem enough (hu : count a ≤ m ε) (hv : m ε ≤ 20*h*count a)
    (ha : |c| *log (20*h) ≤ log (count a)) : budget c b ε ≤ price c (premium b) a := by
  have hx := zero_lt_one.trans (count_gt a)
  have hp := log_pos (count_gt a)
  have hm := hx.trans_le hu
  have hl := log_le_log hm hv
  rw [log_mul (by have := hpos; positivity) hx.ne'] at hl
  have hd := log_le_log hx hu
  have hg := log_le_log hp hd
  have hr := log_le_sub_one_of_pos (div_pos (hp.trans_le hd) hp)
  rw [log_div (hp.trans_le hd).ne' hp.ne',le_sub_iff_add_le,le_div_iff₀ hp] at hr
  have ht : |c| *((log (log (m ε))-log (log (count a)))*log (count a)) ≤ log (count a) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hl,hr]) (abs_nonneg c)).trans ha
  rw [← mul_assoc] at ht
  have hs : c*(log (log (m ε))-log (log (count a))) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (sub_nonneg.mpr hg)).trans
      ((mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul]))
  unfold price premium budget
  linarith only [hs,hl]

theorem affordable {δ d C σ t l : ℝ} {u : Flux.Base} {D : Set ℝ}
    (f : Family δ d C σ l t u D) (w : ℕ) (c b : ℝ) :
    ∀ᶠ ε in 𝓝[D] 0, delay ε ≤ roundAt u l D w ε ∧
      ∀ n, delay ε ≤ n → n ≤ roundAt u l D w ε →
        Affordable (price c (premium b)) ε (budget c b ε) n := by
  have hm := m_top.mono_left (nhdsWithin_mono 0 f.selection.law.positive)
  have hu := (timing f w).1
  have hd := (hm.const_div_atTop 4).const_add (1/(2*h))
  have hh := hpos
  have hl : 1/(2*h)+(0:ℝ) < 1/h := by rw [add_zero]; exact one_div_lt_one_div_of_lt hh (by linarith)
  have hv := tendsto_log_atTop.comp ((tendsto_log_atTop.comp hm).const_mul_atTop
    (by norm_num : (0:ℝ) < 2))
  filter_upwards [hd.eventually_lt hu hl,hu.eventually_le_const (show 1/h < 1 by rw [div_lt_iff₀ hpos,one_mul]; exact speed),
    hm.eventually (eventually_gt_atTop 1),hv.eventually (eventually_ge_atTop (|c| *log (20*h)))]
    with ε ht he hp hg
  have hm := zero_lt_one.trans hp
  have h₀ : delay ε ≤ roundAt u l D w ε := by
    rw [show 1/(2*h)+4/m ε = (m ε/(2*h)+4)/m ε by field_simp] at ht
    simp only [div_lt_div_iff_of_pos_right hm,count,Nat.cast_add] at ht
    apply Nat.ceil_le.mpr
    norm_num at ht
    linarith only [ht]
  refine ⟨h₀,fun n hn hn' a ha hcal => ?_⟩
  have hg' : 2*log (m ε) ≤ count a := by
    unfold count
    rw [Nat.cast_add]
    linarith only [hcal,Nat.cast_nonneg (α := ℝ) 4]
  rcases le_total (m ε) (20*h*count a) with hb|hb
  · left
    refine enough ?_ hb (hg.trans (log_le_log (by have := log_pos hp; positivity) hg'))
    have hl : count a ≤ count (roundAt u l D w ε) := Nat.cast_le.mpr
      (Nat.add_le_add_right (ha.trans hn') _)
    exact hl.trans (by simpa using (div_le_iff₀ hm).mp he)
  right
  have h₁ := (Nat.ceil_le.mp hn : m ε/(2*h) ≤ n)
  rw [div_le_iff₀ (by positivity)] at h₁
  have h₂ : (a:ℝ) ≤ count a := Nat.cast_le.mpr (Nat.le_add_right ..)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 20*h)).trans hb
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2*h)).mp
    linarith only [h₁,h₃]
  linarith only [h₃,mul_le_mul_of_nonneg_right speed.le (Nat.cast_nonneg (α := ℝ) a),hm]

end
end Tidal.Bell
