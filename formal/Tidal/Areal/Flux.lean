import Tidal.Areal.Multiplicity

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical ENNReal

/-! Exact transverse fluxes, with no bound on the number of
crossings and no implicit assumption of injectivity. -/

variable {A c : ℝ} {S : Set Screen} {u : Screen}

def count (A : ℝ) (α : Screen → State) (S : Set Screen) (v : Screen) : ℝ≥0∞ :=
  ∑' u, if u ∈ S ∧ returned A α u v then (1:ℝ≥0∞) else 0

theorem count_eq (A : ℝ) (α : Screen → State) (S : Set Screen) :
    count A α S = number (source A α) (S ∩ valid A α) := by
  funext v
  simp only [count,number,returned_iff,mem_inter_iff,and_assoc]

theorem crossing_flux (A : ℝ) (hS : MeasurableSet S) (hs : ∀ u ∈ S, u 1 ≠ 0) :
    Measurable (count A crossing S) ∧
    (∫⁻ v, count A crossing S v) = ∫⁻ u in S ∩ valid A crossing, ENNReal.ofReal |u 1| := by
  have hc : Continuous crossing := continuous_iff_continuousAt.mpr fun u => (cross_deriv u).continuousAt
  have hm : MeasurableSet (valid A crossing) := hc.measurable (open_accessible A).measurableSet
  rw [count_eq]
  simpa only [abs_neg] using change (hS.inter hm) (g := fun u => -u 1)
    (fun _ hu => cross_jacobian hu.2) (fun _ hu => neg_ne_zero.mpr (hs _ hu.1))

def density (c : ℝ) (u : Screen) : State := ![u 0,u 1,u 2,log c,log (u 3)]

def dDensity (u : Screen) : Slice := ContinuousLinearMap.pi
  ![ContinuousLinearMap.proj 0,ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 2,
    0,(u 3)⁻¹ • ContinuousLinearMap.proj 3]

theorem density_deriv (hu : 0 < u 3) :
    HasStrictFDerivAt (density c) (dDensity u) u := by
  apply hasStrictFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasStrictFDerivAt_apply 0 _
  · exact hasStrictFDerivAt_apply 1 _
  · exact hasStrictFDerivAt_apply 2 _
  · exact hasStrictFDerivAt_const ..
  exact (hasStrictDerivAt_log hu.ne').comp_hasStrictFDerivAt (𝕜 := ℝ)
    (f := fun z : Screen => z 3) u (hasStrictFDerivAt_apply 3 u)

theorem density_det (hu : 0 < u 3) (hc : 0 < c) :
    (column (field (density c u)) (dDensity u)).det = 1/(2*c) := by
  have h : minor 3 (dDensity u) = Matrix.diagonal ![1,1,1,(u 3)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | simp [minor,dDensity,Fin.succAbove]
  rw [volume_column _ _ 3 (fun _ => rfl),h,Matrix.det_diagonal]
  change (-1:ℝ)^3*(-exp (log (u 3))/(2*exp (log c)))*(∏ i : Fin 4, ![1,1,1,(u 3)⁻¹] i) = _
  rw [exp_log hu,exp_log hc]
  simp [Fin.prod_univ_succ]
  field_simp

theorem density_flux (A : ℝ) (hc : 0 < c) (hS : MeasurableSet S) (hs : ∀ u ∈ S, 0 < u 3) :
    Measurable (count A (density c) S) ∧
    (∫⁻ v, count A (density c) S v) =
      ENNReal.ofReal (1/(2*c)) * volume (S ∩ valid A (density c)) := by
  have hm : MeasurableSet (valid A (density c)) := by
    have hd : Measurable (density c) := by
      unfold density
      apply measurable_pi_lambda
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact hd (open_accessible A).measurableSet
  rw [count_eq]
  have hp : 0 < 1/(2*c) := by positivity
  simpa only [abs_of_pos hp,setLIntegral_const] using
    change (hS.inter hm) (g := fun _ => 1/(2*c)) (f := source A (density c))
      (fun u hu => by
        obtain ⟨D,hD,h⟩ := projected hu.2 (density_deriv (hs u hu.1))
        exact ⟨_,hD,h.trans (density_det (hs u hu.1) hc)⟩) (fun _ _ => hp.ne')

end
end Tidal.Areal
