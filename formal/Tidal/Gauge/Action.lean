import Tidal.Gauge.Volume

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

/-- Sign of the actual tetrad, in coordinate order O, X, Y, B. -/
def parity (e : Axis → Four) : ℂ →+* ℂ :=
  if orientation e = 1 then RingHom.id ℂ else starRingEnd ℂ

theorem fixes (e : Axis → Four) (x : ℝ) : parity e x = x := by
  unfold parity
  split <;> simp

theorem norm (e : Axis → Four) (z : ℂ) : ‖parity e z‖ = ‖z‖ := by
  unfold parity
  split <;> simp

theorem equiv (e : Axis → Four) (z : ℂ) : parity e (parity e z) = z := by
  unfold parity
  split <;> simp

variable {e : Axis → Four} (h : Ortho e)
include h

theorem coordinates (z : ℂ) :
    (parity e z).re = z.re ∧ (parity e z).im = orientation e * z.im := by
  rcases dichotomy h with he | he <;> norm_num [parity,he]

theorem observed_eq {d : Jet} (hd : Equations d) :
    observed d e = (parity e).mapMatrix (timed e * Matrix.of (W d.u d.b).entry * (timed e)ᵀ) := by
  have hh (i j : Fin 3) : wedge (e (plus i)) (e (minus i)) j =
      (Complex.I * (orientation e:ℂ))*timed e i j :=
    congrArg (fun M : Mat => M i j) (hodge h)
  have ht (i : Fin 3) : wedge (e (space i)) (e O) = timed e i := rfl
  have hm (M : Mat) (i j : Fin 3) :
      dual M (wedge (e (plus i)) (e (minus i))) (timed e j) =
        (Complex.I * (orientation e:ℂ))*dual M (timed e i) (timed e j) := by
    simp only [Boost.dual,hh,mul_assoc,Finset.mul_sum]
  ext i j : 1
  apply Complex.ext <;>
    simp only [observed,Matrix.of_apply,action hd,ht,hm,pairwise,RingHom.mapMatrix_apply,
      Matrix.map_apply,(coordinates h _).1,(coordinates h _).2,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im]
  ring

omit h in
theorem boost_timed {v : Velocity} (hv : v.unit) : timed (boost v) = matrix v :=
  Matrix.ext fun i j => congrFun (electric_pair hv i) j

omit h in
theorem proper {v : Velocity} (hv : v.unit) : orientation (boost v) = 1 := by
  have he : area (boost v) = Complex.I • timed (boost v) := by
    rw [boost_timed hv]
    exact Matrix.ext (magnetic_pair hv)
  have ho : Ortho (boost v) := orthonormal hv
  have hh := hodge ho
  rw [he] at hh
  have hc := congrArg (fun M : Mat => M*(timed (boost v))ᵀ) hh
  simp only [Matrix.smul_mul,mul_eq_one_comm.mp (orthogonal ho)] at hc
  have hz := congrArg (fun M : Mat => (M 0 0).im) hc
  simpa using hz.symm

def canonical (g : Weaver.Metric) (p : Weaver.Point) : Mat :=
  let d := Vacuum.jet g p
  ((Vacuum.N g p:ℂ)^2)⁻¹ • Matrix.of (W d.u d.b).entry

def measured (g : Weaver.Metric) (p : Weaver.Point) (e : Axis → Four) : Mat :=
  ((Vacuum.N g p:ℂ)^2)⁻¹ • observed (Vacuum.jet g p) e

theorem transform (g : Weaver.Metric) (p : Weaver.Point) :
    measured g p e = (parity e).mapMatrix (timed e * canonical g p * (timed e)ᵀ) := by
  have he : Equations (Vacuum.jet g p) := Vacuum.equations ..
  rw [measured,observed_eq h he]
  simp only [canonical,Matrix.mul_smul,Matrix.smul_mul]
  ext i j : 1
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  rw [map_mul,map_inv₀,map_pow,fixes]

end
end Tidal.Gauge
