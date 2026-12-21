import Tidal.WordEnergy.Mean
import Tidal.WordEnergy.Factors

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


theorem cylinder (x : ℝ) (k : ℕ) :
    gaussMass k (word x k) = ∫ t in Ioo (0:ℝ) 1,
      |deriv (gaussWord (digitPrefix (digits x) k)) t| *
        gaussWeight (gaussWord (digitPrefix (digits x) k) t) := by
  let f := gaussWord (digitPrefix (digits x) k)
  have he : cyl x k = f '' Ioo 0 1 := rfl
  have hs : MeasurableSet (cyl x k) :=
    (measurableEmbedding_gaussWord _).measurableSet_image.mpr measurableSet_Ioo
  have hv : cyl x k ⊆ Ioo (0:ℝ) 1 := cyl_sub (word x k)
  have hg : gaussMass k (word x k) = ∫ t in cyl x k, gaussWeight t := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem hs fun _ ht => (gaussWeight_pos (hv ht).1.le).le)
      measurable_gaussWeight.aestronglyMeasurable,← gaussMeasure_apply hs hv]
    rfl
  rw [hg,he,integral_image_eq_integral_abs_deriv_smul (f := f) (f' := deriv f) measurableSet_Ioo
    (fun _ ht => (hasDerivAt_gaussWord_prefix (digits x) k
      ht.1.le).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (measurableEmbedding_gaussWord _).injective.injOn]
  rfl

theorem evaluate (hx : Point x) (k : ℕ) :
    adjustment x k =
      (scale x k^2*(1+x)*log 2)*gaussMass k (word x k) := by
  rw [adjustment,Line.mass,cylinder,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ ht => identity hx k ht

def offset (x : ℝ) := log ((1+x)*log 2/(1+x^2))
def residual (x : ℝ) (k : ℕ) := log (1+tail x k^2)-log (adjustment x k)

theorem interval (hx : Point x) (k : ℕ) : residual x k ∈ Icc (0:ℝ) (log 2) := by
  have hy : tail x k ∈ Ioo (0:ℝ) 1 := (hx.iter k).1
  obtain ⟨ha,hb⟩ := (first x k).bounds (second x k) (Ioo_subset_Icc_self hy)
  change (1+tail x k^2)/2 ≤ adjustment x k at ha
  have hu := log_le_log (by positivity) ha
  rw [log_div (by positivity) (by norm_num)] at hu
  exact ⟨sub_nonneg.mpr (log_le_log (by linarith only [ha,sq_nonneg (tail x k)]) hb),
    by unfold residual; linarith only [hu]⟩

theorem split (hx : Point x) (k : ℕ) :
    info (word x k) =
      2*log (scale x k)+log (1+x^2)-log (1+tail x k^2)+offset x+residual x k := by
  have hx' := hx.1.1
  have hd := scale_pos hx k
  have hl := log_two_pos
  rw [info,offset,residual,evaluate hx,log_div (by positivity) (by positivity),
    log_mul (by positivity) (mass_pos _).ne',log_mul (by positivity) hl.ne',
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  ring

end
end Tidal.WordEnergy
