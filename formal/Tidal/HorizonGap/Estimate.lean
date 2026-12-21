import Tidal.HorizonGap.Gain

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

def factor (b : ℝ) := 2/b+1/b^3

theorem ceiling (e : Entry o a b C) (κ : ℝ) :
    let A := clock o κ o.a
    let B := clock o κ (o.a + delay o C)
    2*upper A b B + gain o κ b B ≤
      factor b * exp (-A) * exp (-driftRate b C * o.T o.a) := by
  intro A B
  have hc := (o.hpos le_rfl).trans_le e.bound
  have hb := e.density
  have ht : o.a ≤ o.a + delay o C :=
    le_add_of_nonneg_right (div_nonneg e.late (by positivity))
  have hs : B-A ≤ o.T o.a/2 := (span e ht (by linarith)).2.trans'
    (by unfold A B clock elapsed; linarith)
  have hl : driftRate b C * o.T o.a ≤ (B-A)/2 := by
    have hd : 0 < driftRate b C := by unfold driftRate; positivity
    have hv := e.progress (le_refl (o.a+delay o C))
    unfold B A clock
    linarith only [hv,mul_le_mul_of_nonneg_left (o.T_le le_rfl ht) hd.le]
  have hn : exp (-o.T o.a)*exp (B-A) ≤ exp (-driftRate b C * o.T o.a) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [e.late])
  have hu : exp (-(B+A)/2) ≤ exp (-A)*exp (-driftRate b C * o.T o.a) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [e.late])
  unfold LongWave.upper gain factor
  have hx := div_le_div_of_nonneg_right hu hb.le
  have hy := mul_le_mul_of_nonneg_left hn (div_nonneg (exp_pos (-A)).le (pow_nonneg hb.le 3))
  change 2*(exp (-(B+A)/2)/b)+exp (-A)*exp (-o.T o.a)/b^3*exp (B-A) ≤ _
  simp only [div_eq_mul_inv] at hx hy ⊢
  linarith only [hx,hy]

theorem estimate (h : Twin o κ P g) (e : Entry o a b C) (hw : Radial o κ c θ L G)
    (hr : Remaining R (rays G)) (hv : Remaining V (rays g)) (ht : clock o κ o.a ≤ t) :
    R t-V t ≤ factor b * exp (-clock o κ o.a) * exp (-driftRate b C * o.T o.a) := by
  have hc := (o.hpos le_rfl).trans_le e.bound
  have hu : o.a ≤ o.a + delay o C :=
    le_add_of_nonneg_right (div_nonneg e.late (by positivity))
  apply le_trans _ (ceiling e κ)
  apply le_trans _ (add_le_add_left (late e hw hr (time_mono le_rfl hu κ)) _)
  apply le_trans _ (accumulate h e hw hr hv hu (by linarith))
  have hd := decreases (f := R-V) ht (by
    intro s hs
    refine ⟨_,(hr.deriv s).sub (hv.deriv s),?_⟩
    rcases hs.1.eq_or_lt with rfl|hl
    · rw [base_speed g,rays,hw.light le_rfl,h.same,sub_self]
    linarith only [h.faster hw hl])
  exact hd

/-- A single estimate controls the excess at all smaller areas, with
an explicit power of the initial wave number times the initial area. -/
theorem comparison (h : Twin o κ P g) (e : Entry o a b C) (hw : Radial o κ c θ L G)
    (ht : clock o κ o.a ≤ t) :
    lightLeft G t-lightLeft g t ∈
      Ioc 0 (factor b * exp (-clock o κ o.a) * (o.R o.a)^driftRate b C) := by
  have hi := finite e hw
  obtain ⟨R,hr,hr'⟩ := radius hw.toSolution hi
  obtain ⟨V,hv,hv'⟩ := radius h.toSolution (dominated h.toSolution hi fun _ hu => (h.faster hw hu).le)
  rw [← hv' t ht,← hr' t ht,Real.rpow_def_of_pos (o.rpos le_rfl),
    show log (o.R o.a)*driftRate b C = -driftRate b C * o.T o.a by unfold Orbit.T; ring]
  exact ⟨sub_pos.mpr (h.longer hw hr hv ht),estimate h e hw hr hv ht⟩

end
end Tidal.HorizonGap
