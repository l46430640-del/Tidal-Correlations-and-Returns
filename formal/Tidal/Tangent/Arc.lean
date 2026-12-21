import Tidal.Tangent.Balance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tangent
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision Critical Cost
open scoped Matrix Classical Matrix.Norms.Frobenius
variable {M N V W H Y : Mat} {t z : ℂ} {s r x y : ℝ}

/-- A square-root displacement tangent to the null cone, with the
normal correction chosen to meet the sphere exactly. -/
def tilt (t : ℂ) (s : ℝ) := 1-(angle t+1)*s/2
def breadth (t : ℂ) (s : ℝ) := √(s*tilt t s)
def path (V H : Mat) (t : ℂ) (s : ℝ) :=
  along V t (s*angle t) + (breadth t s:ℂ) • H

theorem narrow (t : ℂ) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < tilt t s := by
  have hh : Continuous (tilt t) := by unfold tilt; fun_prop
  exact (hh.continuousAt.eventually (lt_mem_nhds (show 0 < tilt t 0 by simp [tilt]))).filter_mono
    nhdsWithin_le_nhds

theorem tends (V H : Mat) (t : ℂ) :
    Tendsto (path V H t) (𝓝[>] 0) (𝓝 V) := by
  have he : Continuous (path V H t) := by
    unfold path along normal breadth tilt
    fun_prop
  have hv : path V H t 0 = V := by simp [path,along,normal,breadth]
  simpa only [hv] using (he.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

variable (h : Ray M V t) (hh : Optimal M V W t H)
include h hh

theorem allowed (s : ℝ) : Tide (path V H t s) := by
  rw [path,← sub_neg_eq_add,← neg_smul]
  exact Tide.sub (Critical.valid h.tide _) (hh.valid.scale _)

theorem radius (hs : 0 < s) (h₀ : 0 ≤ 1-s) (ht : 0 < tilt t s) :
    weight (M-path V H t s) = (1-s)*clearance M := by
  have ho : Matrix.trace ((M-V)ᴴ*H) = 0 := by
    rw [h.starts,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,Matrix.smul_mul,
      Matrix.trace_smul,hh.low,smul_zero]
  have he : power (M-V) = clearance M^2 := by rw [← square,h.distance];rfl
  apply (sq_eq_sq₀ (show 0 ≤ weight _ from sqrt_nonneg _)
    (mul_nonneg h₀ (clearance_nonneg M))).mp
  rw [square,path,← sub_sub,Critical.segment h.starts,power_sub,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,ho,smul_zero,
    smul_zero,Complex.zero_re,power_smul,power_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,he,hh.size,breadth,sq_sqrt (mul_pos hs ht).le,tilt]
  ring

theorem q_path (hs : 0 < s) (ht : 0 < tilt t s) :
    invariant (path V H t s) = (s:ℂ)*((angle t:ℂ)*invariant M+(tilt t s:ℂ)*invariant H) := by
  have hm : Matrix.trace (along V t (s*angle t)*H) = 0 := by
    rw [along,normal,sub_mul,Matrix.trace_sub,Matrix.smul_mul,Matrix.trace_smul,hh.low,hh.high,
      smul_zero,sub_zero]
  rw [path,← sub_neg_eq_add,← neg_smul,invariant_sub,invariant_smul,Matrix.mul_smul,
    Matrix.trace_smul,hm,smul_zero,along,Critical.linear h.null h.starts,neg_sq,
    ← Complex.ofReal_pow,breadth,sq_sqrt (mul_pos hs ht).le,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end
end Tidal.Tangent
