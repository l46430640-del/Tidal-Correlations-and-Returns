import Tidal.Barrier.Clock

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Barrier
noncomputable section
open scoped NNReal

open Real Turn
open scoped ContDiff ENat
variable {o : Orbit} {s t u v K κ A P R e L : ℝ}
open Stability
variable {ι : Type} [Fintype ι] {U : Point → ι → ℝ}

def price (o : Orbit) (L s : ℝ) := |rate o s| * (L * Exposure.cost o (time o s))

def exponent (o : Orbit) (t L s : ℝ) :=
  L * (Exposure.action o t - Exposure.action o (time o s)) + (s-start o t)/(1-start o t)

theorem first (ht : o.a ≤ t) (L : ℝ) : exponent o t L (start o t) = 0 := by
  simp [exponent,initial ht]

theorem price_nonneg (o : Orbit) (hl : 0 ≤ L) (s : ℝ) : 0 ≤ price o L s :=
  mul_nonneg (abs_nonneg _) (mul_nonneg hl (zero_le_one.trans (Exposure.one_le (active ..))))

theorem strict (o : Orbit) (t : ℝ) : 0 < 1 / (1-start o t) :=
  one_div_pos.mpr (sub_pos.mpr (lt_of_le_of_lt (neg_nonpos.mpr (sqrt_nonneg _)) zero_lt_one))

theorem dexponent (o : Orbit) (t L : ℝ) (hs : s ≤ 0) :
    HasDerivAt (exponent o t L) (price o L s + 1/(1-start o t)) s := by
  have he := (Exposure.daction (active o s)).comp s (step o s)
  apply (((he.const_sub (Exposure.action o t)).const_mul L).add
    (((hasDerivAt_id' s).sub_const (start o t)).div_const (1-start o t))).congr_deriv
  rw [price,abs_of_nonpos (negative o hs),rate]
  ring

theorem cap (h : Exposure.Strip o κ K t) (hL : 0 ≤ L)
    (hs : s ∈ Icc (start o t) 0) :
    exponent o t L s ≤ L*(24*Landing.clock o κ t)+1 := by
  have he : Exposure.action o o.a ≤ Exposure.action o (time o s) :=
    increasing (a := o.a) (b := time o s) (f := Exposure.action o)
      (fun _ hu => ⟨_,Exposure.daction hu.1,mul_nonneg (o.npos hu.1).le
        (zero_le_one.trans (Exposure.one_le hu.1))⟩)
      (left_mem_Icc.mpr (active ..)) (right_mem_Icc.mpr (active ..)) (active ..)
  apply add_le_add (mul_le_mul_of_nonneg_left (le_trans _ h.integrated) hL)
  · exact (div_le_one (one_div_pos.mp (strict o t))).mpr (sub_le_sub_right
      (hs.2.trans zero_le_one) _)
  · exact sub_le_sub_left he _

theorem propagate (h : Exposure.Strip o κ K t) (hp : 0 < P) (hl : 0 ≤ L) (he : 0 ≤ e)
    (hc : Continuous U) (hm : ∀ s, Function.Periodic (fun y => U (s,y)) P)
    (hi : ∀ y, ‖U (start o t,y)‖ ≤ e)
    (hd : ∀ p : Point, p.1 ∈ Icc (start o t) 0 → ‖U p‖ ≤ R →
      Bound U (price o L p.1) p.1 p.2)
    (hs : s ∈ Icc (start o t) 0) (x : ℝ) :
    min ‖U (s,x)‖ R ≤ e*exp (L*(24*Landing.clock o κ t)+1) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (cap h hl hs)) he)
  exact weighted hp he (fun _ _ => hc.continuousAt) (fun _ _ => hm _)
    (first h.active L) (fun _ hu => dexponent o t L hu.2)
    (L := price o L) (k := fun u => price o L u + 1/(1-start o t))
    (fun _ _ => lt_add_of_pos_right _ (strict o t))
    (fun _ _ => add_pos_of_nonneg_of_pos (price_nonneg o hl _) (strict o t))
    (fun _ _ => hi _) (fun _ hu => hd _ hu.1) hs x

end
end Tidal.Barrier
