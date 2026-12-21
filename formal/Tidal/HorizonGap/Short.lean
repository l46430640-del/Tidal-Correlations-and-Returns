import Tidal.HorizonGap.Strict

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

theorem span (e : Entry o a b C) (ht : o.a ≤ t) (hs : t-o.a ≤ delay o C) :
    elapsed o t ∈ Icc (b*(t-o.a)) (o.T o.a/2) := by
  have hc := (o.hpos le_rfl).trans_le e.bound
  have hl := deriv_compare (f := fun s => b*s) (g := o.T) ht fun s hu =>
    ⟨_,_,(hasDerivAt_id' _).const_mul b,o.dT hu.1,by
      rw [mul_one]; exact e.initial hu.1 (by linarith [hu.2])⟩
  have hu := deriv_compare (f := o.T) (g := fun s => C*s) ht fun s hu =>
    ⟨_,_,o.dT hu.1,(hasDerivAt_id' _).const_mul C,by
      rw [mul_one]; exact (o.n_lt hu.1).le.trans ((o.h_le le_rfl hu.1).trans e.bound)⟩
  rw [delay,le_div_iff₀ (by positivity)] at hs
  unfold elapsed
  constructor <;> linarith

theorem torque (e : Entry o a b C) (ht : o.a ≤ t) (hs : t-o.a ≤ delay o C) :
    o.j t^2 ≤ exp (-o.T o.a) := by
  have hc := (o.hpos le_rfl).trans_le e.bound
  rw [delay,le_div_iff₀ (by positivity)] at hs
  apply le_trans _ (LongWave.force e.node e.bound ht (by linarith))
  rw [Orbit.j,mul_pow,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    abs_of_pos (cosh_pos _),mul_assoc,← sq_abs (sinh _),sq (|sinh (o.s t)|)]
  gcongr
  rw [abs_sinh,← cosh_abs]
  linarith [Real.exp_pos (-|o.s t|),sinh_eq |o.s t|,cosh_eq |o.s t|]

theorem cost (e : Entry o a b C) (ht : o.a ≤ t) (hs : t-o.a ≤ delay o C) :
    defect o t ≤ 2*exp (-o.T o.a)*elapsed o t := by
  have hd := deriv_compare (f := fun s => -o.e s) (g := fun s => 2*exp (-o.T o.a)*o.T s) ht
    (fun s hu => ⟨_,_,(o.de hu.1).neg,(o.dT hu.1).const_mul _,by
      linarith only [mul_le_mul_of_nonneg_left (torque e hu.1 (by linarith [hu.2])) (o.npos hu.1).le]⟩)
  unfold elapsed
  linarith only [hd,at_most ht]

theorem decay (x : ℝ) : exp (-2*x)*x ≤ exp (-x) := by
  have hh : x ≤ exp x := by linarith [add_one_le_exp x]
  exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq
    (by rw [← exp_add,show -2*x+x = -x by ring])

theorem Twin.control (h : Twin o κ P g) (e : Entry o a b C) (ht : o.a ≤ t)
    (hs : t-o.a ≤ delay o C) : error o κ g t ≤ exp (-o.T o.a)/b := by
  have hb := e.density
  have hd := deriv_compare (f := error o κ g)
    (g := fun s => exp (-o.T o.a)/b*(1-exp (-elapsed o s))) ht (by
    intro s hu
    have hv : s-o.a ≤ delay o C := by linarith only [hs,hu.2]
    refine ⟨_,_,h.d_error hu.1,((d_elapsed hu.1).neg.exp.const_sub 1).const_mul _,?_⟩
    have h₀ : 0 ≤ error o κ g s :=
      mul_nonneg (exp_pos _).le (sub_nonneg.mpr (h.ge hu.1))
    have ha : 0 < o.e o.a := o.active
    have hx : 0 < vertical o κ g s := positive ..
    apply le_trans (sub_le_self _ (by positivity))
    calc
      _ ≤ exp (-o.T o.a)*(exp (-2*elapsed o s)*elapsed o s) := by
        linarith only [mul_le_mul_of_nonneg_left (cost e hu.1 hv) (exp_pos (-2*elapsed o s)).le]
      _ ≤ exp (-o.T o.a)*exp (-elapsed o s) :=
        mul_le_mul_of_nonneg_left (decay _) (exp_pos _).le
      _ ≤ _ := by
        field_simp
        exact mul_le_mul_of_nonneg_left (e.initial hu.1 hv) (exp_pos _).le)
  rw [h.zero,show elapsed o o.a = 0 by exact sub_self _] at hd
  simp only [neg_zero,exp_zero,sub_self,mul_zero,sub_zero] at hd
  exact hd.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le))

end
end Tidal.HorizonGap
