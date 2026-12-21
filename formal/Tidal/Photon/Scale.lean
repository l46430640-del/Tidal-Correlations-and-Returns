import Tidal.Optical.Volume
import Tidal.Optical.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

/-- Fiber dilation leaves all three angles unchanged. -/
def scale (a : ℝ) (z : Space) : Space :=
  ((a • z.1.1,![z.1.2 0,a*z.1.2 1]),z.2)

@[simp] theorem scale_one (z : Space) : scale 1 z = z := by
  refine Prod.ext (Prod.ext (one_smul ℝ _) ?_) rfl
  ext i; fin_cases i <;> simp [scale]

theorem scale_mul (a b : ℝ) (z : Space) : scale a (scale b z) = scale (a*b) z := by
  refine Prod.ext (Prod.ext (smul_smul ..) ?_) rfl
  ext i; fin_cases i <;> simp [scale,mul_assoc]

theorem scale_linear (a : ℝ) : IsLinearMap ℝ (scale a) where
  map_add x y := by
    refine Prod.ext (Prod.ext (smul_add ..) ?_) rfl
    ext i; fin_cases i <;> simp [scale,mul_add]
  map_smul b x := by
    refine Prod.ext (Prod.ext (smul_comm ..) ?_) rfl
    ext i; fin_cases i <;> simp [scale,mul_left_comm]

def dilation (a : ℝ) : Space →L[ℝ] Space :=
  (scale_linear a).mk' _ |>.toContinuousLinearMap

def homothety (ha : a ≠ 0) : Space ≃L[ℝ] Space :=
  { dilation a with
    invFun := scale a⁻¹
    left_inv := fun z => (scale_mul _ _ z).trans (by rw [inv_mul_cancel₀ ha,scale_one])
    right_inv := fun z => (scale_mul _ _ z).trans (by rw [mul_inv_cancel₀ ha,scale_one])
    continuous_toFun := (dilation a).continuous
    continuous_invFun := (dilation a⁻¹).continuous }

theorem momentum_scale (a : ℝ) (g : FinalGauge o c) (z : Space) :
    mechanical g (scale a z) = a * mechanical g z := by
  simp only [mechanical,scale,Matrix.cons_val,Pi.smul_apply,smul_eq_mul]
  ring

/-- The invariant domain of the causal Hamiltonian in phase space with
a varying rest mass. At zero mass it is the punctured cotangent bundle. -/
def alive (a : ℝ) := {z : Space | a ≠ 0 ∨ z.1.1 ≠ 0 ∨ z.1.2 1 ≠ 0}

theorem open_domain : IsOpen {p : ℝ × Space | p.2 ∈ alive p.1} :=
  (isOpen_ne_fun continuous_fst continuous_const).union
    ((isOpen_ne_fun (by fun_prop) continuous_const).union (isOpen_ne_fun (by fun_prop) continuous_const))

theorem open_alive (a : ℝ) : IsOpen (alive a) :=
  open_domain.preimage (show Continuous (fun z : Space => (a,z)) by fun_prop)

theorem live_of_free (g : FinalGauge o c) (hz : mechanical g z ≠ 0) (a : ℝ) :
    z ∈ alive a := by
  by_cases he : z.1.1 = 0
  · exact .inr (.inr (by simpa [mechanical,he] using hz))
  exact .inr (.inl he)

end
end Tidal.Photon
