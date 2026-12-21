import Tidal.Jets.Complete
import Tidal.Disk.Primitive
import Mathlib.Analysis.Calculus.Deriv.Prod

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Jets
noncomputable section
open scoped NNReal

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {f g : ℂ × P → ℂ} {p : P} {x : ℂ × P} {r t : ℝ}

def axis (P : Type*) [Zero P] : ℂ × P := (1,0)

def along (t : ℝ) (z : ℂ × P) : ℂ × P := (t * z.1,z.2)

def density (g : ℂ × P → ℂ) (t : ℝ) (z : ℂ × P) := z.1 * g (along t z)

def primitive (g : ℂ × P → ℂ) (z : ℂ × P) := ∫ t in (0:ℝ)..1, density g t z

def extend (f g : ℂ × P → ℂ) (z : ℂ × P) :=
  f (0,z.2) + primitive g z

omit [NormedSpace ℂ P] [NormedAddCommGroup P] in
theorem center (f g : ℂ × P → ℂ) (p : P) : extend f g (0,p) = f (0,p) := by
  simp [extend,primitive,density]

omit [NormedSpace ℂ P] in
theorem within (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ ball (0,p) r) :
    along t x ∈ ball (0,p) r := by
  simp only [mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff,along,norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at hx ⊢
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hx.1,hx.2⟩

theorem diff_along (t : ℝ) (x : ℂ × P) : DifferentiableAt ℂ (along t (P := P)) x :=
  (differentiableAt_fst.const_mul _).prodMk differentiableAt_snd

theorem along_axis (t : ℝ) (x : ℂ × P) :
    fderiv ℂ (along t) x (axis P) = (t:ℂ) • axis P := by
  unfold along
  rw [DifferentiableAt.fderiv_prodMk (differentiableAt_fst.const_mul _)
    differentiableAt_snd, fderiv_const_mul differentiableAt_fst, fderiv_fst, fderiv_snd]
  simp [axis,Prod.smul_mk]

theorem diff_density (hg : DifferentiableAt ℂ g (along t x)) :
    DifferentiableAt ℂ (density g t) x :=
  differentiableAt_fst.mul (hg.comp x (diff_along t x))

theorem radial (hg : DifferentiableAt ℂ g (along t x)) :
    HasDerivAt (fun s : ℝ => (s:ℂ) * g (along s x)) (D (axis P) (density g t) x) t := by
  have ht : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have hx : HasDerivAt (fun s => along s x) (x.1 • axis P) t := by
    simpa [axis,Prod.smul_mk,along] using
      (ht.mul_const x.1).prodMk (hasDerivAt_const t x.2)
  have hd := ht.mul ((hg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hx)
  change HasDerivAt _ (fderiv ℂ (Prod.fst * (g ∘ along t)) x (axis P)) _
  rw [fderiv_mul differentiableAt_fst (hg.comp x (diff_along t x)), fderiv_fst,
    fderiv_comp x hg (diff_along t x), add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, along_axis, map_smul]
  have he : ((fderiv ℂ g (along t x)).restrictScalars ℝ) (x.1 • axis P) =
      x.1 • (fderiv ℂ g (along t x)) (axis P) := map_smul (fderiv ℂ g (along t x)) _ _
  rw [he] at hd
  convert! hd using 1
  simp [axis]
  ring

end
end Tidal.Jets
