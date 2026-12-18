import Tidal.Grid.Order
import Tidal.Rival.Jump

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy Deviation Crossover Rival
open Watch (time Sampled)

variable {R i a k : ℕ} {x y z ε Z P : ℝ}

private theorem product (hx : Point x) (ha : a ≤ i) :
    Q x a * Q (gaussMap^[a] x) (i-a) ≤ 2*Q x i := by
  have ht : sum x (a+(i-a)) = sum x a+sum (gaussMap^[a] x) (i-a) := birkhoffSum_add ..
  rw [Nat.add_sub_of_le ha] at ht
  rw [← log_le_log_iff (mul_pos (Q_pos ..) (Q_pos ..)) (mul_pos two_pos (Q_pos ..)),
    log_mul (Q_pos ..).ne' (Q_pos ..).ne',log_mul two_ne_zero (Q_pos ..).ne']
  linarith only [ht,(hx.logQ i).2,(hx.logQ a).1,((hx.iter a).logQ (i-a)).1]

private theorem transport (hx : Point x) (hj : 1/thin i < jump x i)
    (hm : time x (i+1) ≤ m ε) (hz : Point z) (he : Agree i x z)
    (hd : |x-z| ≤ 3*width x i) (ha : a ≤ i) (hp : Sampled z ε a P) :
    |gaussMap^[a] x-P| ≤ 64*thin i^2/Q (gaussMap^[a] x) (i-a)^2 := by
  have ht := (thin_mem i).1
  have hv := Q_pos x (i+1)
  have hl := Q_pos (gaussMap^[a] x) (i-a)
  rw [jump,div_lt_div_iff₀ ht (Q_pos ..),one_mul] at hj
  have hq : Q x a * Q (gaussMap^[a] x) (i-a) ≤ 2*thin i*Q x (i+1) := by
    linarith only [product hx ha,hj]
  have hu : Q x a^2 * width x i ≤ 4*thin i^2/Q (gaussMap^[a] x) (i-a)^2 := by
    rw [width,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have hb := pow_le_pow_left₀ (mul_pos (Q_pos ..) hl).le hq 2
    linarith only [hb]
  have hb := (Watch.expansion_bounds hx hz (he.mono ha)).2
  have hn := hp.trans (exp_le_exp.mpr (show -(2*m ε) ≤ time x a-time x (i+1)
    by linarith only [Watch.time_nonneg x a,Watch.time_nonneg x (i+1),hm]))
  have h₀ (i) : exp (time x i) = Q x i^2 := by
    rw [time,two_mul,exp_add,exp_log (Q_pos ..),sq]
  rw [exp_sub,h₀,h₀,← mul_one_div] at hn
  rw [h₀] at hb
  change _ ≤ _ * width x i at hn
  rw [abs_sub_comm] at hn
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [abs_sub_le (gaussMap^[a] x) (gaussMap^[a] z) P,hn,hb,
    mul_le_mul_of_nonneg_left hd (sq_nonneg (Q x a)),hu,
    mul_nonneg (sq_nonneg (Q x a)) (width_pos x i).le]

structure Coincide (R : ℕ) (Z x P : ℝ) (k : ℕ) : Prop where
  error : |x-P| ≤ (1/2:ℝ)^k * (exp (-Z)/4)
  code : ∀ d ≤ places R Z, display R d x = display R d P

theorem Coincide.bound (h : Coincide R Z x P k) : |x-P| ≤ exp (-Z) :=
  h.error.trans ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1))).trans (by linarith [exp_pos (-Z)]))

/-- For a fixed large jump, the same digits work for all nearby base
points in the cylinder and all sampled phases from nearby trials. -/
def Protected (R : ℕ) (Z ε y : ℝ) (i : ℕ) :=
  ∀ z, Point z → Agree i y z → |y-z| ≤ 2*width y i →
    ∀ a ≤ i, ∀ P, Sampled z ε a P → Coincide R Z (gaussMap^[a] y) P (i-a)

theorem Clear.protect (h : Clear R Z x i) (hx : Point x) (hj : 1/thin i < jump x i)
    (hm : time x (i+1) ≤ m ε) (hy : Point y) (he : Agree (i+1) x y) :
    Protected R Z ε y i := by
  have hl := (Watch.diameter hx hy he).trans (comparable x i).2
  intro z hz hv hd a ha P hp
  rw [← (same he).1] at hd
  have hw := width_pos x i
  have h₁ := transport hx hj hm hy (he.mono i.le_succ) (by linarith only [hl,hw]) ha
    (P := gaussMap^[a] y) (by simp [Sampled]; positivity)
  have h₂ := transport hx hj hm hz
    (fun j hj => (he j (by omega)).trans (hv j hj))
    (by linarith only [abs_sub_le x y z,hl,hd]) ha hp
  refine ⟨?_,fun d hh => (h.2 a ha _ h₁ d hh).symm.trans (h.2 a ha _ h₂ d hh)⟩
  have ht := (len_bounds (gaussMap^[a] x) (i-a)).1.trans (decay ..)
  rw [mul_comm,← div_div] at ht
  have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg (thin i))
  rw [abs_sub_comm] at h₁
  rw [div_eq_mul_inv] at h₁ h₂
  rw [one_div] at hu
  linarith only [h₁,h₂,abs_sub_le (gaussMap^[a] y) (gaussMap^[a] x) P,hu,
    mul_le_mul_of_nonneg_left h.1 (show 0 ≤ (1/2:ℝ)^(i-a) by positivity)]

end
end Tidal.Grid
