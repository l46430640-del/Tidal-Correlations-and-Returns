import Tidal.Watch.Median

open Set Filter Topology Real
namespace Tidal.Watch.Horizon
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {x y : ℝ} {k n : ℕ}

/-- Two more digits pay for both endpoints. The estimate is pointwise
and has no exceptional set. -/
theorem inside (hx : Point x) (H : 4*|x-y| < exp (-sum x (k+2))) : y ∈ cyl x k := by
  let u := gaussMap^[k] x
  let v := gaussMap^[k+1] x
  have hu : u ∈ Ioo (0:ℝ) 1 := (hx.iter _).1
  have hv : v ∈ Ioo (0:ℝ) 1 := (hx.iter _).1
  have hp : 0 < u*v := mul_pos hu.1 hv.1
  have hl : u*v ≤ u := mul_le_of_le_one_right hu.1.le hv.2.le
  have hr : u*v ≤ 1-u := by
    have hd := (digits x k).pos
    rw [hx.nat_digit] at hd
    have h : 1 ≤ (digit x k:ℝ) := by exact_mod_cast hd
    have he : 1/u = digit x k + v := hx.reciprocal k
    have h' := (le_div_iff₀ hu.1).mp (show 1+v ≤ 1/u by rw [he]; gcongr)
    linarith
  have hm : (u*v)^2 ≤ u*v := pow_le_of_le_one hp.le (hl.trans hu.2.le) (by decide)
  have h₀ : exp (-sum x k) ≤ 2*len x k := by
    rw [← le_log_iff_exp_le (mul_pos zero_lt_two (len_pos _ _)),
      log_mul two_ne_zero (len_pos _ _).ne']
    linarith only [(abs_le.mp (hx.information k)).2]
  have he : exp (-sum x (k+2)) = exp (-sum x k)*(u*v)^2 := by
    have he : -sum x (k+2) = -sum x k+(log (u*v)+log (u*v)) := by
      rw [log_mul hu.1.ne' hv.1.ne']
      unfold sum
      rw [birkhoffSum_succ,birkhoffSum_succ]
      unfold Entropy.cost u v
      ring
    rw [he,exp_add,exp_add,exp_log hp,sq]
  rw [he] at H
  have hs := mul_le_mul_of_nonneg_right h₀ (sq_nonneg (u*v))
  have hm' := hm.trans hr
  obtain ⟨w,hw,hf⟩ := local_inverse (y := y) hx (sq_pos_of_pos hp) (hm.trans hl)
    (by change u ≤ _; linarith) (by linarith only [hs,H])
  refine ⟨w,?_,hf⟩
  have hh := hm.trans hl
  change u - _ < w ∧ w < u + _ at hw
  exact ⟨by linarith,by linarith⟩

/-- A changed median test inside a cylinder forces a tail of twos.
Its expansion rate is strictly below the Gauss rate. -/
theorem slow (hx : Point x) (ha : n ≤ k)
    (ht : ∀ i, n ≤ i → i < k → digit x i = 2) :
    sum x k - sum x n ≤ 2*log 3*(k-(n:ℝ)) := by
  induction k,ha using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hd := ht k hk (Nat.lt_succ_self _)
    have hc := ih fun i hi hi' => ht i hi (hi'.trans k.lt_succ_self)
    have hq : 1/gaussMap^[k] x ≤ 3 := by
      rw [hx.reciprocal,hd,Nat.cast_ofNat]
      linarith only [(hx.iter (k+1)).1.2]
    have hu := log_le_log (one_div_pos.mpr (hx.iter k).1.1) hq
    rw [one_div,log_inv] at hu
    rw [show sum x (k+1) = sum x k + Entropy.cost (gaussMap^[k] x) from
      birkhoffSum_succ _ _ _ _,Entropy.cost,Nat.cast_add,Nat.cast_one]
    linarith only [hu,hc]

def Matches (x y : ℝ) (n : ℕ) :=
  y ∈ Ioo (0:ℝ) 1 ∧ ∀ j ≤ n, bit (gaussMap^[j] y) = bit (gaussMap^[j] x) ∧ digit y j = digit x j

theorem certify (hx : Point x) (hk : n < k)
    (hs : 2*log 3*(k-(n:ℝ)) < sum x k - sum x n)
    (H : 4*|x-y| < exp (-sum x (k+2))) : Matches x y n := by
  have hy := inside hx H
  refine ⟨cyl_sub _ hy,fun j hj => ⟨?_,(cylinder_step hx hy (hj.trans_lt hk)).2.2.2⟩⟩
  by_contra he
  exact hs.not_ge (slow hx hk.le fun i hi hu => locked hx hy (Ne.symm he) (hj.trans hi) hu)

end
end Tidal.Watch.Horizon
