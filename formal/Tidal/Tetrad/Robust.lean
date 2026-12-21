import Tidal.Tetrad.Resolve
import Tidal.Science.Slow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tetrad
noncomputable section
open scoped NNReal

open Real Turn Geometry Replica Tidal.Frame Tides
open Particle (Velocity)
open Boost (Four)
open Gauge (Ortho Rotation parity spatial)
open scoped Classical Matrix
variable {s : Model} {r : Reference} {K t x T : ℝ} {M N U : Mat} {v : Velocity} {e : Axis → Four}

open Pilot (Plane)
open FreeFall (track tangentAt)
open Transport Scattering
variable {μ q ξ : Plane} {l d C L : ℝ}

open Shadow Pulse Generic
variable {a : Train} {A y : ℝ} {b : Letter.Logbook A C y}

variable {i : ℕ} {β δ η θ u : ℝ} {γ : ℝ → ℝ} {w : ℝ → Velocity}

open Letter
variable {g : Weaver.Metric} {W P : Mat} {σ D ε c : ℝ}

open Optics

variable {τ z σ₀ : ℝ}
variable (f : Excerpt r.o (angle s r μ q) (velocity s r μ q) d b)

variable (h : Radial s r) (hw : Optical.Travel r.o l)


include f h hw

/-- The observer may approach the critical sphere by a different
fraction at every sample. The same K works for all exponents. -/
theorem robust (hf : Fast s μ q) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ a : ℝ, 0 ≤ a → ∀ N : Mat,
      weight (N-reading s μ q T e) ≤
        (1-era r d b i ^ (-a))*Cost.clearance (reading s μ q T e) →
      Cost.Resolves N (era r d b i) (log (intensity s T (track s μ q T)))
        ((K+2*a)*log (era r d b i)) := by
  obtain ⟨K,hk,he⟩ := fast_field f h hw hf
  refine ⟨K,hk,?_⟩
  filter_upwards [he,(era_late f).eventually (eventually_ge_atTop 1)] with i hi ht T hT e he a ha N hn
  have hp := zero_lt_one.trans_le ht
  have hu : (1-era r d b i ^ (-a)) ∈ Ico (0:ℝ) 1 := by
    refine ⟨sub_nonneg.mpr ?_,sub_lt_self 1 (rpow_pos_of_pos hp _)⟩
    simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le ht (neg_nonpos.mpr ha)
  have hh := (hi T hT e he).2.noise hu hn
  rwa [sub_sub_cancel,log_rpow hp,show K*log (era r d b i)-2*(-a*log (era r d b i)) =
    (K+2*a)*log (era r d b i) by ring] at hh

theorem still_lower (hf : ¬Fast s μ q) :
    ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
      3*era r d b i < log (Cost.clearance (reading s μ q T e)) := by
  obtain ⟨K,_,he⟩ := slow_field f h hw hf
  filter_upwards [he,(era_late f).eventually (Selection.log_dominated 1 K)] with i hi hl T ht e he
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  have ha := active (b.within_arc hu)
  have hh := (sqrt_le_iff.mp ((Liouville.phi_le ha).trans (Duration.third b.track.tail ha))).2
  have hp : log (intensity s T (track s μ q T)) < 0 := by
    rw [← hT,intensity_at f h (b.dated hu)]
    exact log_neg (b.a.o.φpos ha) (hh.trans_lt (by norm_num))
  rw [pow_one] at hl
  linarith only [hp,hl,(abs_le.mp (hi T ht e he).2.2.2).1]

theorem still_digits (hf : ¬Fast s μ q) {dates : ℕ → ℝ} {axes : ℕ → Axis → Four}
    (he : ∀ᶠ i in atTop, dates i ∈ band r d b i ∧ Attached s μ q (dates i) (axes i)) :
    Tendsto (fun i => Precision.digits (reading s μ q (dates i) (axes i))/i) atTop (𝓝 0) := by
  obtain ⟨g,p⟩ := realize b
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨_,hp⟩ := f.typical.exists_pair
  have hm := he.mono fun _ hi => ((band_iff h f.starts.time).mp hi.1).1
  have ht := (p.slowArea (mt hc.mp hf)).digits hp.left.moving (Set.mem_singleton _)
    (Axes.standard b) (τ := ages r d b dates) (hm.mono fun _ hi => in_band hi)
  apply ht.congr'
  filter_upwards [he,hm] with i hi hu
  obtain ⟨ht',ha⟩ := hi
  have hb := b.dated hu
  have hT := ((band_iff h f.starts.time).mp ht').2
  rw [← hT] at ha
  have hn := matrix f h hb ha
  rw [hT] at hn
  rw [ages,weyl p hb,Precision.digits,Precision.digits,hn.precision.exactRadius]

end
end Tidal.Tetrad
