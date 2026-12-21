import Tidal.Records.Frequency
import Tidal.Geometry.Rest
import Mathlib.Data.Real.Pointwise

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

open scoped Pointwise
open Spectral Tides

theorem homogeneous {z : ℂ} (hz : z ≠ 0) (M : Mat) :
    ratio (z • M) = ratio M := by
  have he : moduli (z • M) = ‖z‖ • moduli M := by
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hd := mul_div_cancel₀ w hz
      refine ⟨‖w/z‖,⟨w/z,(scaled hz).mp ?_,rfl⟩,?_⟩
      · rwa [hd]
      · change ‖z‖ * ‖w/z‖ = _
        rw [← norm_mul,hd]
    rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨z*w,(scaled hz).mpr hw,norm_mul ..⟩
  have hp := norm_pos_iff.mpr hz
  rw [ratio,he,sSup_smul_of_nonneg hp.le,sInf_smul_of_nonneg hp.le,
    smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hp.ne',ratio]

def observed (s : Model) (γ : ℝ → ℝ) (T : ℝ) := s.index (T,γ T)

def parameter (s : Model) (γ : ℝ → ℝ) (T : ℝ) := ratio (s.physical (T,γ T))

def passages (s : Model) (γ : ℝ → ℝ) :=
  {T | (observed s γ T).im = 0 ∧ (observed s γ T).re < 0}

def endings (s : Model) (γ : ℝ → ℝ) :=
  {T | (observed s γ T).im = 0 ∧ 1 < (observed s γ T).re}

theorem invariant {e : Axis → Boost.Four} (h : Gauge.Ortho e) :
    ratio (s.rest (T,γ T) e) = parameter s γ T := by
  simp only [parameter,ratio,(s.observer _ h).2]

def Copies (s : Model) (r : Reference) (γ : ℝ → ℝ) :=
  ∀ᶠ t in atTop, Copy s r t (γ (r.clock t))

theorem index (h : Copy s r t (γ (r.clock t))) :
    observed s γ (r.clock t) = S (pose r.o t (r.line γ t)) :=
  h.index.trans (physical_index (pose_valid h.1 _) (lapse_pos h.1 _))

theorem Copies.crossings (h : Copies s r γ) :
    ∀ᶠ t in atTop, t ∈ completion r.o (r.line γ) ↔ r.clock t ∈ endings s γ := by
  filter_upwards [h] with t ht
  simp only [completion,endings,mem_ofPred_eq,finish,index ht]

theorem Copies.pair (h : Copies s r γ) :
    Match r (Device.curvature.events r.o (r.line γ))
      (Device.curvature.value r.o (r.line γ) Chronicles.rest) (passages s γ) (parameter s γ) := by
  constructor
  · filter_upwards [h] with t ht
    simp only [Device.events,passages,mem_ofPred_eq,passage,index ht]
  filter_upwards [h] with t ht
  have hu : (r.units s:ℂ) ≠ 0 := by exact_mod_cast (r.positive s).ne'
  change _ = ratio (s.physical (r.site t (γ (r.clock t))))
  rw [ht.physical,homogeneous (pow_ne_zero _ hu)]
  simp only [Device.value,ratio,Boost.rest,Gauge.moduli_rotate (Boost.orthogonal (rests t))]
  rfl

end
end Tidal.Records
