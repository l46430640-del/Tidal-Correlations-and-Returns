import Tidal.Replica.Angular
import Tidal.Rigidity.Witness
import Tidal.Geometry.Gauss

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Replica
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature
open scoped ContDiff ENat
variable {s : Model} {r : Reference} {x y t T a b E P : ℝ} {G W : World}
  {A J : Set ℝ} {p : Weaver.Point}

/-- Only four of the angular connection derivatives are needed. -/
theorem rescale {q Q f F : Rates} {n : ℝ} (he : Q = Vacuum.scale n q)
    (hb : ∀ i j k, gamma F i j k = n^2*gamma f i j k) (i j : Fin 3) :
    (Frame.W Q F).entry i j = (n:ℂ)^2 * (Frame.W q f).entry i j := by
  have hw : F.w = n^2*f.w := hb .X .O .X
  have hu : F.v = n^2*f.v := hb .X .O .Y
  have hy : F.g = n^2*f.g := hb .X .B .X
  have hz : F.z = n^2*f.z := hb .X .B .Y
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Frame.W,Frame.E,Frame.M,combine,Frame.Sym.entry,he,Vacuum.scale,hw,hu,hy,hz,sq] <;> ring

namespace Copy
variable (h : Copy s r t x)
include h

theorem normal :
    Matrix.of (Weyl (r.polar t x).jet) = ((r.o.n t:ℂ)^2) • s.normalWeyl (r.site t x) := by
  rw [s.measured]
  ext i j
  have hq : (r.polar t x).valid := pose_valid h.1 _
  simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,
    (Polar.equations hq).weyl,
    (s.equations (r.site t x)).weyl]
  exact rescale h.rates.symm h.angular i j

theorem physical :
    s.physical (r.site t x) =
      ((r.units s:ℂ)^2) • Tides.physical (r.polar t x) (r.ell t x) := by
  have hu : (r.units s:ℂ) ≠ 0 := by exact_mod_cast (r.positive s).ne'
  have hn : (r.o.n t:ℂ) ≠ 0 := by exact_mod_cast (r.o.npos h.1).ne'
  rw [Model.physical,Tides.physical,h.normal,← h.lapse,smul_smul,smul_smul]
  congr 1
  push_cast
  field_simp

theorem index :
    s.index (r.site t x) = Tides.special (Tides.physical (r.polar t x) (r.ell t x)) := by
  have hu : (r.units s:ℂ) ≠ 0 := by exact_mod_cast (r.positive s).ne'
  rw [Model.index,h.physical,Tides.units (pow_ne_zero _ hu)]

theorem scalar :
    s.scalar (r.site t x) = (r.units s:ℂ)^4*Rigidity.scalar r.o (t,r.angle x) := by
  rw [Model.scalar,h.physical,smul_pow,Matrix.trace_smul,smul_eq_mul,← pow_mul]
  rfl

theorem tidal :
    s.tidal (r.site t x) =
      ((tr (r.polar t x).rates:ℂ)^2)⁻¹ • Matrix.of (Weyl (r.polar t x).jet) := by
  have hu : (r.units s:ℂ) ≠ 0 := by exact_mod_cast (r.positive s).ne'
  have hl : (r.ell t x:ℂ) ≠ 0 := by exact_mod_cast (lapse_pos h.1 (r.angle x)).ne'
  rw [Model.tidal,h.expansion,h.physical,Tides.physical,smul_smul,smul_smul]
  congr 1
  push_cast
  field_simp


end Copy

end
end Tidal.Replica
