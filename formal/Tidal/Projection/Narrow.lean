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

variable {Q : Z s.K}

theorem narrow (hp : ∀ᶠ i in s.u, power (m i) ≠ 0)
    (hinv : Read s (fun i => 1/power (m i)) 0)
    (hq : CRead s (fun i => invariant (m i)) Q) :
    Read s (fun i => slack (m i)/power (m i)) 1 := by
  have he := (Read.one s).sub (hq.normSq.mul (hinv.pow 2))
  simp only [Complex.normSq_eq_norm_sq,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
  have hr : Read s (fun i => (slack (m i)/power (m i))^2) 1 := by
    apply he.congr
    filter_upwards [hp] with i hi
    rw [div_pow (slack (m i)),slack_sq]
    field_simp
  obtain ⟨a,ha,ha'⟩ := hr.of_square
  have hn := ha.nonneg (.of_forall fun _ => div_nonneg (sqrt_nonneg _) (pos _))
  rwa [(sq_eq_sq₀ hn zero_le_one).mp (ha'.trans (one_pow 2).symm)] at ha

theorem parameters (hp : ∀ᶠ i in s.u, power (m i) ≠ 0)
    (hinv : Read s (fun i => 1/power (m i)) 0)
    (hq : CRead s (fun i => invariant (m i)) Q) :
    CRead s (fun i => slope (m i)*(power (m i):ℂ)) (Q/2) ∧
    CRead s (fun i => slope (m i)) 0 ∧
    Read s (fun i => base (m i)/slack (m i)) 1 := by
  have hn := narrow hp hinv hq
  have hu := (Read.one s).add hn
  rw [one_add_one_eq_two] at hu
  have ht : CRead s (fun i => slope (m i)*(power (m i):ℂ)) (Q/2) := by
    have hd := hu.cast
    rw [map_ofNat] at hd
    apply (hq.div hd two_ne_zero).congr
    filter_upwards [hp] with i hi
    rw [← div_self hi,← add_div,Complex.ofReal_div,div_div_eq_mul_div,slope,div_mul_eq_mul_div]
  refine ⟨ht,?_,?_⟩
  · have hh := ht.mul hinv.cast
    rw [map_zero,mul_zero] at hh
    apply hh.congr
    filter_upwards [hp] with i hi
    rw [Complex.ofReal_div,Complex.ofReal_one,one_div,mul_inv_cancel_right₀
      (Complex.ofReal_ne_zero.mpr hi)]
  have hr := (hu.div (Read.two s) two_ne_zero).div hn one_ne_zero
  rw [div_self two_ne_zero,div_one] at hr
  apply hr.congr
  filter_upwards [hp] with i hi
  rw [← div_self hi,← add_div,div_right_comm _ _ 2,div_div_div_cancel_right₀ hi,base]

end
end Tidal.Projection
