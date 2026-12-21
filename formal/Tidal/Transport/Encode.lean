import Tidal.Transport.Gauge
import Tidal.Replica.Regular
import Tidal.Optical.Form

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

/-- Changes of marked coordinates on the cover. The antiderivatives
absorb the holonomy of the initial connection. -/
def lift (s : Model) (r : Reference) (x : ℝ) (ξ : Plane) : Plane :=
  ![factor s r*(ξ 0+antiderivative (s.b 0) x),scale s r*(ξ 1+antiderivative (s.b 1) x)]

def encode (s : Model) (r : Reference) (z : Space) : Space :=
  (launch s r z.1.1 z.1.2,lift s r (z.1.2 0) z.2)

def pull (r : Reference) (μ : Plane) : Plane := ![μ 0,μ 1/exp r.κ]

def extract (s : Model) (r : Reference) (μ q : Plane) : Plane :=
  ![r.label (q 0),q 1/scale s r+shift s μ (r.label (q 0))]

def drop (s : Model) (r : Reference) (x : ℝ) (ξ : Plane) : Plane :=
  ![ξ 0/factor s r-antiderivative (s.b 0) x,ξ 1/scale s r-antiderivative (s.b 1) x]

def decode (s : Model) (r : Reference) (z : Space) : Space :=
  ((pull r z.1.1,extract s r (pull r z.1.1) z.1.2),drop s r (r.label (z.1.2 0)) z.2)

@[simp] theorem push_pull (r : Reference) (μ : Plane) : push r (pull r μ) = μ := by
  ext i
  fin_cases i <;> simp [push,pull,mul_div_cancel₀ _ (exp_pos _).ne']

@[simp] theorem pull_push (r : Reference) (μ : Plane) : pull r (push r μ) = μ := by
  ext i
  fin_cases i <;> simp [push,pull,mul_div_cancel_left₀ _ (exp_pos _).ne']

@[simp] theorem extract_inject (s : Model) (r : Reference) (μ q : Plane) :
    extract s r μ (inject s r μ q) = q := by
  ext i
  fin_cases i <;> simp [extract,inject,mul_div_cancel_left₀ _ (scale_pos s r).ne']

@[simp] theorem inject_extract (s : Model) (r : Reference) (μ q : Plane) :
    inject s r μ (extract s r μ q) = q := by
  ext i
  fin_cases i <;> simp [extract,inject,mul_div_cancel₀ _ (scale_pos s r).ne']

@[simp] theorem decode_encode (s : Model) (r : Reference) (z : Space) :
    decode s r (encode s r z) = z := by
  simp only [encode,decode,launch,pull_push,extract_inject]
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [inject,lift,drop,mul_div_cancel_left₀ _ (factor_pos s r).ne',
    mul_div_cancel_left₀ _ (scale_pos s r).ne']

@[simp] theorem encode_decode (s : Model) (r : Reference) (z : Space) :
    encode s r (decode s r z) = z := by
  simp only [encode,decode,launch,push_pull,inject_extract]
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> simp [extract,lift,drop,mul_div_cancel₀ _ (factor_pos s r).ne',
    mul_div_cancel₀ _ (scale_pos s r).ne']

theorem smooth_shift (s : Model) : ContDiff ℝ ∞ (Function.uncurry (shift s)) := by
  have hb := s.initial.smooth
  unfold Function.uncurry shift
  fun_prop

theorem smooth_encode (s : Model) (r : Reference) : ContDiff ℝ ∞ (encode s r) := by
  have hb := s.initial.smooth
  have ha (i) := antiderivative_smooth (hb i)
  refine ContDiff.prodMk (ContDiff.prodMk (contDiff_pi.mpr ?_) (contDiff_pi.mpr ?_))
    (contDiff_pi.mpr ?_)
  all_goals intro i; fin_cases i <;>
    simp [inject,push,lift,shift,Reference.angle] <;> fun_prop

theorem smooth_decode (s : Model) (r : Reference) : ContDiff ℝ ∞ (decode s r) := by
  have hb := s.initial.smooth
  have ha (i) := antiderivative_smooth (hb i)
  refine ContDiff.prodMk (ContDiff.prodMk (contDiff_pi.mpr ?_) (contDiff_pi.mpr ?_))
    (contDiff_pi.mpr ?_)
  all_goals intro i; fin_cases i <;>
    simp [extract,pull,drop,shift,Reference.label] <;> fun_prop

def chart (s : Model) (r : Reference) : Space ≃ₜ Space where
  toFun := encode s r
  invFun := decode s r
  left_inv := decode_encode s r
  right_inv := encode_decode s r
  continuous_toFun := (smooth_encode ..).continuous
  continuous_invFun := (smooth_decode ..).continuous

end
end Tidal.Transport
