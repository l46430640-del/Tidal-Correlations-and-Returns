import Tidal.Streak.Visits
import Tidal.Streak.Band
import Tidal.Resolution.Test

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

def pin := 1/(3+median)
def side (σ : ℝ) (n : ℕ) := σ*(-1:ℝ)^n
def Sign (σ : ℝ) := σ = 1 ∨ σ = -1

variable {x σ v : ℝ} {n : ℕ}

theorem pin_bounds : 1/4 + 1/100 < pin ∧ pin < 1/3 - 1/100 := by
  have hp := Fluctuation.mark.1
  unfold pin
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [center.1,center.2]

theorem Sign.side (hs : Sign σ) (n : ℕ) : Sign (side σ n) := by
  unfold Sign Streak.side
  rcases hs with rfl|rfl <;> rcases neg_one_pow_eq_or ℝ n with h|h <;> simp [h]

def target (σ v : ℝ) : Set ℝ :=
  if σ = 1 then Ioo pin (pin+v) else Ioo (pin-v) pin

theorem inside (h : x ∈ target σ v) (hv : v ≤ 1/100) : 1/4 < x ∧ x < 1/3 := by
  unfold target at h
  split at h <;> constructor <;> linarith only [pin_bounds.1,pin_bounds.2,h.1,h.2,hv]

theorem target_size (σ : ℝ) (hv : 0 < v) : volume.real (target σ v) = v := by
  unfold target
  split <;> rw [Real.volume_real_Ioo,max_eq_left (by linarith)] <;> ring

theorem aim (hs : Sign σ) (hv : v ≤ 1/100) (h : x ∈ target σ v) :
    digit x 0 = 3 ∧ 0 < σ*(median-gaussMap x) ∧ |gaussMap x-median| < 16*v := by
  obtain ⟨hl,hu⟩ := inside h hv
  have hx : 0 < x := by linarith
  have hd : ⌊1/x⌋₊ = 3 := by
    rw [Nat.floor_eq_iff (by positivity),Nat.cast_ofNat,le_div_iff₀ hx,div_lt_iff₀ hx]
    constructor <;> linarith
  have hp : 0 < pin := by linarith [pin_bounds.1]
  have he : (median-gaussMap x)*(x*pin) = x-pin := by
    rw [gaussMap,Int.fract,← Int.natCast_floor_eq_floor (by positivity),hd,Nat.cast_ofNat]
    have ht : median = 1/pin-3 := by rw [pin,one_div_one_div]; ring
    nth_rw 1 [ht]
    field_simp
    ring
  refine ⟨hd,?_,?_⟩
  · apply pos_of_mul_pos_left _ (mul_pos hx hp).le
    rw [mul_assoc,he]
    rcases hs with rfl|rfl <;> norm_num [target] at h ⊢ <;> linarith
  have hh : |x-pin| < v := by
    unfold target at h
    split at h <;> rw [abs_lt] <;> constructor <;> linarith [h.1,h.2]
  rw [← he,abs_mul,abs_of_pos (mul_pos hx hp),abs_sub_comm] at hh
  have hh' : 1/16 ≤ x*pin := by
    have hb : 1/4 < pin := by linarith [pin_bounds.1]
    linarith only [mul_le_mul hl.le hb.le (by norm_num) hx.le]
  linarith only [hh,mul_le_mul_of_nonneg_left hh' (abs_nonneg (gaussMap x-median))]

def Close (x σ t : ℝ) (n : ℕ) :=
  (∃ i, n = i+1 ∧ digit x i = 3) ∧
  0 < side σ n*(median-gaussMap^[n] x) ∧ |gaussMap^[n] x-median| < 16*t

theorem approach {r : ℕ → ℝ} (hr : Resolution.Scale r) (hd : ¬Summable r)
    (hs : Sign σ) {M : ℝ} (hM : 100 ≤ M) :
    ∀ᵐ x ∂phase, ∃ᶠ n in atTop, Close x σ (r n/M^2) n := by
  let U := fun i : ℕ => target (side σ (i+1)) (r (i+1)/M^2)
  have hp : 0 < M := by linarith
  have hv (i : ℕ) : r (i+1)/M^2 ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [(hr (i+1)).2,hM]
  have hu (i : ℕ) : U i ⊆ Mixing.J := by
    intro t h
    obtain ⟨hl,ht⟩ := inside h (hv i)
    exact ⟨by linarith,by linarith⟩
  have hm (i : ℕ) : MeasurableSet (U i) := by
    unfold U target
    split <;> exact measurableSet_Ioo
  have hc (i : ℕ) : OrdConnected (U i) := by
    unfold U target
    split <;> exact ordConnected_Ioo
  have he : ¬Summable (fun i => volume.real (U i)) := by
    have h (i : ℕ) : volume.real (U i) = r (i+1)/M^2 :=
      target_size _ (div_pos (hr _).1 (by positivity))
    simp_rw [h,div_eq_mul_inv]
    rwa [summable_mul_right_iff (by positivity),summable_nat_add_iff]
  filter_upwards [returns hu hm hc he] with x hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,hi,ht⟩ := frequently_atTop.mp hx N
  obtain ⟨h₁,h₂,h₃⟩ := aim (hs.side _) (hv i) ht
  exact ⟨i+1,by omega,⟨i,rfl,h₁⟩,by rw [Function.iterate_succ_apply']; exact h₂,
    by rw [Function.iterate_succ_apply']; exact h₃⟩

end
end Tidal.Streak
