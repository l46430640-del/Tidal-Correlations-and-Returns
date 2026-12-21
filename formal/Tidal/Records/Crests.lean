import Tidal.Records.Spectra
import Tidal.Replica.Inference

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

def peaks (s : Model) (γ : ℝ → ℝ) := {T | IsLocalMax (Replica.length s (γ T)) T}

def decode (s : Model) (γ : ℝ → ℝ) (b : Bool) (T : ℝ) :=
  Panorama.parameter (if b then Panorama.fromBalance (Optics.balance (s.physical (T,γ T)))
    else Panorama.fromInvariant (Passage.quotient (s.scalar (T,γ T))))

theorem scalar {e : Axis → Boost.Four} (h : Gauge.Ortho e) :
    decode s γ false T = Panorama.parameter (Panorama.fromInvariant
      (Passage.quotient (Matrix.trace (s.rest (T,γ T) e ^ 2)))) := by
  rw [decode,Passage.quotient,Passage.quotient,s.imaginary _ h,s.trace_power _ h,
    (Gauge.coordinates h _).1]
  rfl

theorem peaks_iff (h : Normal s r x) :
    ∀ᶠ t in atTop, summits r.o (fun _ => r.angle x) t ↔ r.clock t ∈ peaks s (fun _ => x) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [h,h.local_copy,eventually_gt_atTop N] with t ht hu hn
  change (∀ᶠ a in 𝓝 t, Frame.U r.o a (r.angle x) ≤ Frame.U r.o t (r.angle x)) ↔
    (∀ᶠ T in 𝓝 (r.clock t), s.U (T,x) ≤ s.U (r.site t x))
  have hh : Tendsto r.time (𝓝 (r.clock t)) (𝓝 t) := by
    simpa only [Reference.left ht.1] using r.continuous_time.tendsto (r.clock t)
  constructor
  · intro hq
    filter_upwards [hu,hh.eventually hq] with T he hT
    have hl := he.1.length
    rw [Reference.site,Reference.right he.2.le] at hl
    rw [hl,ht.length]
    exact mul_le_mul_of_nonneg_left hT (exp_pos _).le
  intro hq
  filter_upwards [(Reference.clock_diff ht.1).continuousAt.eventually hq,
    eventually_ge_nhds hn] with a ha hb
  change s.U (r.site a x) ≤ _ at ha
  rwa [(hN a hb).length,ht.length,mul_le_mul_iff_right₀ (exp_pos _)] at ha

theorem peak_pair (h : Normal s r x) (b : Bool) :
    Match r ((Device.length b).events r.o (fun _ => r.angle x))
      ((Device.length b).value r.o (fun _ => r.angle x) Chronicles.rest)
      (peaks s (fun _ => x)) (decode s (fun _ => x) b) := by
  refine ⟨peaks_iff h,?_⟩
  filter_upwards [h] with t ht
  change Summits.decode b r.o t (r.angle x) = decode s (fun _ => x) b (r.clock t)
  have hl := ht.normal_ratio
  have hq := ht.quotient
  rw [Reference.site] at hl hq
  simp only [Summits.decode,Summits.scalar,Summits.normal,decode,hl,hq]

end
end Tidal.Records
