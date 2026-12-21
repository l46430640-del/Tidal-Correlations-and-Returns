import Tidal.Projection.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

variable {A : Three (Z s.K)} {k : ι → ℝ} {z : Z s.K}

theorem polarize (hm : MRead s m A) (hn : MRead s n (z • A)) (hp : total A ≠ 0) :
    CRead s (fun i => Matrix.trace (n i * (m i)ᴴ)/(power (m i):ℂ)) z ∧
    Read s (fun i => power (n i)/power (m i)) (ns z) := by
  have ht : Matrix.trace (A*Aᴴ) = cx (total A) := by
    apply (trace_read (hm.mul (adjoint_read hm))).eq hm.power.cast
    exact .of_forall fun i => by dsimp only; rw [Matrix.trace_mul_comm,Optics.trace_power]
  have hu := trace_read (hn.mul (adjoint_read hm))
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,ht] at hu
  have hp' := (map_ne_zero cx).mpr hp
  have hr := hu.div hm.power.cast hp'
  rw [mul_div_cancel_right₀ _ hp'] at hr
  have hs : total (z • A) = ns z * total A := by
    simp only [total,Matrix.smul_apply,smul_eq_mul,map_mul]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,mul_add]
  have hv := hn.power.div hm.power hp
  rw [hs,mul_div_cancel_right₀ _ hp] at hv
  exact ⟨hr,hv⟩

/-- The ratio of mixed traces and that of powers stay finite even as
the two unscaled matrices diverge. -/
theorem joint (hm : MRead s (fun i => (k i:ℂ) • m i) A)
    (hn : MRead s (fun i => (k i:ℂ) • (m i)^2) (z • A)) (hp : total A ≠ 0) (hk : Read s k 0) :
    CRead s (fun i => mixed (m i)/(power (m i):ℂ)) z ∧
    Read s (fun i => power (m i^2)/power (m i)) (ns z) ∧
    Read s (fun i => 1/power (m i)) 0 := by
  obtain ⟨hu,hv⟩ := polarize hm hn hp
  have he : ∀ᶠ i in s.u, k i ≠ 0 := by
    filter_upwards [hm.power.nonzero hp] with i hi
    rw [power_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hi
    exact fun h => hi (by rw [h];ring)
  have hr := (hk.pow 2).div hm.power hp
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at hr
  refine ⟨hu.congr ?_,hv.congr ?_,hr.congr ?_⟩
  · filter_upwards [he] with i hi
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
      power_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_mul,Complex.ofReal_pow,
      ← mul_assoc,← sq,mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hi))]
    rfl
  · filter_upwards [he] with i hi
    rw [power_smul,power_smul,mul_div_mul_left _ _ (pow_ne_zero _
      (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hi)))]
  filter_upwards [he] with i hi
  rw [power_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_mul_eq_div_div,
    div_self (pow_ne_zero _ hi)]

end
end Tidal.Projection
