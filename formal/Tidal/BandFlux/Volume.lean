import Tidal.BandFlux.Chart

open Set Filter Topology Metric MeasureTheory
namespace Tidal.BandFlux
noncomputable section
open scoped NNReal

open Real Flux Areal
open Turn (State)
open scoped ENNReal Classical
variable {A N H L C T : ℝ} {B : Set ℝ} {S : Set Screen} {u v : Screen} {x : State}


def table (a r z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,0,0,0;0,r,a,0;
     0,1/a,2*r*z/(1+r^2*z),r^2*z/(1+r^2*z)-z/(1+z);
     0,2/a,-4*r/(1-r^2),1-2*z/(1+z)]

theorem matrix (u : Screen) :
    LinearMap.toMatrix' (jet u).toLinearMap = table (u 1) (u 2) (exp (u 3)) := by
  ext i j
  change jet u (Pi.single j 1) i = _
  fin_cases i <;> fin_cases j <;>
    simp [jet,coord,table] <;> ring

theorem determinant {a r z : ℝ} (ha : a ≠ 0) (hr : 0 < 1-r^2) (hz : 0 < z) :
    (table a r z).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single 0]
  case h₀ => intro j _ hj; fin_cases j <;> first | exact (hj rfl).elim | simp [table]
  case h₁ => simp
  rw [Matrix.det_fin_three]
  let b := r^2*z/(1+r^2*z)-z/(1+z)
  let c := 1-2*z/(1+z)
  change (-1:ℝ)^0*1*(r*(2*r*z/(1+r^2*z))*c - r*b*(-4*r/(1-r^2)) -
    a*(1/a)*c + a*b*(2/a) + 0*(1/a)*(-4*r/(1-r^2)) - 0*(2*r*z/(1+r^2*z))*(2/a)) = -1
  unfold b c
  field_simp
  ring

theorem volume_jet (hu : Good u) : (jet u).det = -1 := by
  change (jet u).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix',matrix]
  exact determinant hu.1 hu.small (exp_pos _)

theorem area (hu : Good u) (hv : u ∈ valid A atZero) :
    ∃ D : Block, HasStrictFDerivAt (source A atZero) D u ∧ D.det = u 1*u 2 := by
  obtain ⟨D,hd,he⟩ := cross_jacobian (u := sheet u) (A := A) hv
  refine ⟨D.comp (jet u),hd.comp u (derivative hu),?_⟩
  have hh : (D.comp (jet u)).det = D.det * (jet u).det := by
    change (D.toLinearMap.comp (jet u).toLinearMap).det = _
    rw [LinearMap.det_comp]
  rw [hh,he,volume_jet hu]
  simp [sheet]

theorem flux (A : ℝ) (hm : MeasurableSet S) (hs : ∀ u ∈ S, Good u) :
    Measurable (count A atZero S) ∧
    (∫⁻ v, count A atZero S v) = ∫⁻ u in S ∩ valid A atZero, ENNReal.ofReal (|u 1| * u 2) := by
  have hm' : Measurable sheet := by unfold sheet; apply measurable_pi_lambda; intro i; fin_cases i <;> simp <;> fun_prop
  have hv : MeasurableSet (valid A atZero) :=
    ((continuous_iff_continuousAt.mpr fun u => (cross_deriv u).continuousAt).measurable.comp hm')
      (open_accessible A).measurableSet
  rw [count_eq]
  obtain ⟨h,h'⟩ := change (f := source A atZero) (hm.inter hv)
    (g := fun u => u 1*u 2) (fun u hu => area (hs u hu.1) hu.2)
    (fun u hu => mul_ne_zero (hs u hu.1).1 (hs u hu.1).2.1.ne')
  exact ⟨h,h'.trans (setLIntegral_congr_fun (hm.inter hv) fun u hu => by
    rw [abs_mul,abs_of_pos (hs u hu.1).2.1])⟩

end
end Tidal.BandFlux
