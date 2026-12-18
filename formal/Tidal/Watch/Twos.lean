import Tidal.Watch.Median
import Tidal.Watch.Ahead

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y z r ε : ℝ} {i j n : ℕ}

theorem missed (h : common future r ε < common digit r ε) :
    common future r ε ∈ disputed future r ε := by
  have ha : (disputed digit r ε).Nonempty := by
    by_contra hn
    rw [common,common,not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at h
    omega
  exact Nat.sInf_mem ⟨_,rollover ha⟩

/-- If the bits end earlier, every guaranteed length after the
first missed prediction equals two. This includes closed intervals
whose endpoint lands exactly on the median. -/
theorem twos (hz : z ∈ input r ε) (hi : common future r ε < i)
    (hd : i < common digit r ε) : digit z i = 2 := by
  obtain ⟨x,hx,y,hy,hh⟩ := missed (hi.trans hd)
  have hc : Agree (common digit r ε) x y := by
    intro j hj
    apply PNat.eq
    rw [hx.1.nat_digit,hy.1.nat_digit]
    exact correct hx hy hj
  have hy' : y ∈ cyl x (common digit r ε) := by
    rw [cyl,same_word.mp hc]
    exact hy.1.mem _
  exact (correct hz hx hd).trans (locked (i := common future r ε+1) hx.1 hy' hh hi hd)

theorem two_distance (hx : Point x) (he : digit x i = 2) :
    gaussMap^[i] x-median = gaussMap^[i] x*median*(median-gaussMap^[i+1] x) := by
  have h := hx.reciprocal i
  rw [he,Nat.cast_ofNat] at h
  have hp := (hx.iter i).1.1
  have hm := median_reciprocal.1
  have e := (div_eq_iff hp.ne').mp h
  have d := (div_eq_iff hm.ne').mp median_reciprocal.2.2
  linear_combination gaussMap^[i] x * d - median * e

private theorem contracts (hx : Point x) (he : digit x i = 2) :
    4*|gaussMap^[i] x-median| ≤ |gaussMap^[i+1] x-median| := by
  have hp := (hx.iter i).1.1
  have hm := median_reciprocal.1
  have h := hx.reciprocal i
  rw [he,Nat.cast_ofNat] at h
  have ht : gaussMap^[i] x ≤ 1/2 := le_of_one_div_le_one_div (by norm_num)
    (by rw [one_div_one_div,h]; linarith only [(hx.iter (i+1)).1.1])
  have hs : median ≤ 1/2 := le_of_one_div_le_one_div (by norm_num)
    (by rw [one_div_one_div,median_reciprocal.2.2]; linarith only [hm])
  have hb : 4*(gaussMap^[i] x*median) ≤ 1 := by nlinarith only [ht,hs,hp,hm]
  have ha := two_distance hx he
  rw [ha,abs_mul,abs_of_pos (mul_pos hp hm),abs_sub_comm median,← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) hb

/-- A run of twos can only postpone the end of the integer
forecast when the missed binary test was close to its threshold. -/
theorem proximity (hz : z ∈ input r ε) {k : ℕ} (hb : common future r ε < i)
    (hd : i+k ≤ common digit r ε) :
    (4:ℝ)^k*|gaussMap^[i] z-median| ≤ 1 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero,one_mul,abs_le]
    obtain ⟨hu,hv⟩ := (hz.1.iter i).1
    constructor <;> linarith only [hu,hv,median_reciprocal.1,median_reciprocal.2.1]
  | succ k ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (contracts hz.1 (twos hz hb (by omega)))
      (by positivity : (0:ℝ) ≤ 4^k)).trans (ih (i := i+1) (by omega) (by omega))

/-- All error intervals containing the true phase, simultaneously.
The two forecast lengths differ by at most a logarithmic amount. -/
theorem Typical.deficit (hx : Typical x) :
    ∀ᶠ a : ℕ in atTop, ∀ r ε, gaussMap^[a] x ∈ input r ε →
      let B := common future r ε
      let D := common digit r ε
      2^(D-B-1) ≤ a+B+3 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hx.base.safe
  filter_upwards [eventually_ge_atTop N] with a ha r ε hz
  intro B D
  by_cases h : B < D
  · have hp := proximity hz (k := D-B-1) (i := B+1) (Nat.lt_succ_self B)
      (show B+1+(D-B-1) ≤ D by omega)
    rw [← Function.iterate_add_apply,add_comm (B+1)] at hp
    have ht := (hN (a+(B+1)) (by omega) _ le_rfl).2.2
    have he := (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 4^(D-B-1) by positivity)).trans hp
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (pow_pos (size_pos _) _),one_mul,
      show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm (2:ℕ),pow_mul] at he
    have hm := le_of_sq_le_sq he (size_pos _).le
    unfold size at hm
    push_cast at hm
    rw [show a+B+3 = a+(B+1)+2 by omega]
    exact_mod_cast hm
  rw [show D-B-1 = 0 by omega,pow_zero]
  omega

end
end Tidal.Watch
