import Tidal.Alert.Decision
import Tidal.Watch.Contrast

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)

variable {α : Type} {f : Bool × ℕ → α}
    {x y K m p q M : ℝ} {a n : ℕ}

/-- The two numbers are within the inner halves of the error bars.
The comparison itself always uses the full bars. -/
def Input (x y : ℝ) (a : ℕ) (p q M : ℝ) :=
  |p-gaussMap^[a] x| ≤ exp (-M)/2 ∧ |q-gaussMap^[a] y| ≤ exp (-M)/2

def yes (f : Bool × ℕ → α) (p q M : ℝ) :=
  ∃ j, Found f p q (exp (-M)) j

structure Verdict (f : Bool × ℕ → α) (n a : ℕ) (t m K p q M : ℝ) : Prop where
  correct : ∀ j, Found f p q (exp (-M)) j → a+j = n
  sufficient : m+K*log m ≤ t+M → yes f p q M
  necessary : yes f p q M → m-K < t+M ∧ |t-log |p-q|-m| ≤ K

structure Price (f : Bool × ℕ → α) (x y m K : ℝ) (n a : ℕ) : Prop where
  different : split f x y n
  before : a < n
  blind : ∀ M, time x a+M ≤ m-K → |gaussMap^[a] x-gaussMap^[a] y| ≤ exp (-M)/2
  compare : ∀ M p q, Input x y a p q M → Verdict f n a (time x a) m K p q M

theorem signal (hi : Input x y a p q M) (hf : yes f p q M) {L : ℝ}
    (hl : exp (time x a-m-L) ≤ |gaussMap^[a] x-gaussMap^[a] y|)
    (hu : |gaussMap^[a] x-gaussMap^[a] y| ≤ exp (time x a-m+L))
    (hb : L+1 ≤ K) :
    m-K < time x a+M ∧ |time x a-log |p-q|-m| ≤ K := by
  obtain ⟨j,hj⟩ := hf
  have h₂ := hj.apart
  have d := log_two_lt_d9
  have h₁ := abs_sub_abs_le_abs_sub (p-q) (gaussMap^[a] x-gaussMap^[a] y)
  have h₃ := abs_sub_abs_le_abs_sub (gaussMap^[a] x-gaussMap^[a] y) (p-q)
  rw [abs_sub_comm (gaussMap^[a] x-gaussMap^[a] y)] at h₃
  have h₄ : |p-q-(gaussMap^[a] x-gaussMap^[a] y)| ≤ exp (-M) := by
    rw [show p-q-(gaussMap^[a] x-gaussMap^[a] y) = p-gaussMap^[a] x-(q-gaussMap^[a] y) by ring]
    linarith only [abs_sub (p-gaussMap^[a] x) (q-gaussMap^[a] y),hi.1,hi.2]
  have hp : 0 < |p-q| := by linarith only [exp_pos (-M),h₂]
  have ht₁ := log_le_log (exp_pos _) (show exp (time x a-m-L) ≤ 2*|p-q| by
    linarith only [hl,h₃,h₂,h₄,hp])
  have ht₂ := log_le_log hp (show |p-q| ≤ 2*exp (time x a-m+L) by
    linarith only [hu,h₁,h₂,h₄])
  rw [log_mul two_pos.ne' hp.ne',log_exp] at ht₁
  rw [log_mul two_pos.ne' (exp_pos _).ne',log_exp] at ht₂
  have ht₃ := log_lt_log (exp_pos _) (show exp (-M) < |p-q| by linarith only [h₂,hp])
  rw [log_exp] at ht₃
  rw [abs_le]
  exact ⟨by linarith only [ht₂,ht₃,hb,d],by linarith only [ht₂,hb,d],by linarith only [ht₁,hb,d]⟩

def Covered (z m L : ℝ) (n a : ℕ) :=
  ∀ w, |w-gaussMap^[a] z| ≤ exp (time z a-m-L*log m) →
    Matches (gaussMap^[a] z) w (n-a)

theorem Covered.ready {L : ℝ} (h : Covered x m L n a) (hm : 1 ≤ log m)
    (hK : L+1 ≤ K) (hv : m+K*log m ≤ time x a+M)
    (hp : |p-gaussMap^[a] x| ≤ exp (-M)/2) : certain p (exp (-M)) (n-a) := by
  apply certain.of_bound (hp.trans (half_le_self (exp_pos _).le))
  intro w hw
  apply h
  apply hw.trans
  rw [← exp_log two_pos,← exp_add,exp_le_exp]
  linarith only [hm,hv,mul_le_mul_of_nonneg_right hK (zero_le_one.trans hm),log_two_lt_d9]

theorem price {L B : ℝ} (hx : Point x) (hy : Point y)
    (h₁ : exp (-m-L) ≤ |x-y|) (h₂ : |x-y| ≤ exp (-m+L))
    (hl : L+3 ≤ K) (hm : 1 ≤ log m)
    (hn : split f x y n) (ha : a < n) (hd : Deviation.Agree a x y)
    (hc : Covered x m B n a) (ht : Covered y m B n a) (hB : B+1 ≤ K) :
    Price f x y m K n a := by
  have he : time x a = time y a := by rw [time,time,same_Q hd]
  obtain ⟨hp,hq⟩ := Watch.expansion_bounds hx hy hd
  have hupp : |gaussMap^[a] x-gaussMap^[a] y| ≤ exp (time x a-m+(L+2)) := by
    refine (hq.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
    rw [show (4:ℝ) = exp (log 2+log 2) by rw [exp_add,exp_log two_pos]; norm_num,
      ← exp_add,← exp_add,exp_le_exp]
    linarith only [log_two_lt_d9]
  refine ⟨hn,ha,fun M hM => hupp.trans ?_,fun M p q hi => ?_⟩
  · rw [le_div_iff₀ two_pos,← exp_log two_pos,← exp_add,exp_log two_pos,exp_le_exp]
    linarith only [hM,hl,log_two_lt_d9]
  have hu := fun j => found_iff (j := j) hn ha.le
    (hi.1.trans (half_le_self (exp_pos _).le)) (hi.2.trans (half_le_self (exp_pos _).le))
  refine ⟨fun j hj => ((hu j).mp hj).2.2,fun hv => ?_,fun hf => ?_⟩
  · exact ⟨n-a,(hu _).mpr ⟨hc.ready hm hB hv hi.1,ht.ready hm hB (he ▸ hv) hi.2,
      Nat.add_sub_of_le ha.le⟩⟩
  apply signal hi hf _ hupp (by linarith only [hl])
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans hp)
  rw [← exp_add,exp_le_exp]
  linarith

end
end Tidal.Alert
