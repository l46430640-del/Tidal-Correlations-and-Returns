import Tidal.Tetrad.Field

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


include f
theorem shift_bound (hK : 0 < K) (C : ℝ) :
    ∃ J > 0, ∀ᶠ i in atTop, K*log (b.area i)+C ≤ J*log (era r d b i) := by
  refine ⟨2*K+|C|,by positivity,?_⟩
  filter_upwards [(tendsto_log_atTop.comp (era_late f)).eventually (eventually_ge_atTop 1),
    b.area_top.eventually (shift_log r.κ)] with i hi ht
  have he : log (b.area i) ≤ 2*log (era r d b i) := by rw [era_eq f]; exact ht.2.2.2
  linarith only [mul_le_mul_of_nonneg_left he hK.le,le_abs_self C,
    le_mul_of_one_le_right (abs_nonneg C) (show 1 ≤ log (era r d b i) from hi)]

include h hw

theorem fast_field (hf : Fast s μ q) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
      |T-era r d b i| ≤ K*log (era r d b i) ∧
      Cost.Resolves (reading s μ q T e) (era r d b i)
        (log (intensity s T (track s μ q T))) (K*log (era r d b i)) := by
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨K,hk,he⟩ := b.both_times (hc.mpr hf)
  obtain ⟨J,hj,hJ⟩ := shift_bound f hk (|log ((factor s r)^2)| + |r.κ|)
  refine ⟨J,hj,?_⟩
  filter_upwards [he,hJ] with i hi hz T ht e he
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  have ht' := b.dated hu
  obtain ⟨hy,hv⟩ := hi _ hu
  rw [← hT] at he ⊢
  have hr' := (matrix f h ht' he).resolves hv r.κ
  rw [intensity_at f h ht',era_eq f]
  rw [era_eq f] at hz
  refine ⟨?_,hr'.valid,hr'.clock.trans (by linarith only [hz]),hr'.field.trans
    (by linarith only [hz])⟩
  rw [clock f.starts ht',add_sub_add_right_eq_sub]
  linarith only [hy,hz,abs_nonneg (log ((factor s r)^2)),abs_nonneg r.κ]

theorem slow_field (hf : ¬Fast s μ q) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
      Quiet (reading s μ q T e) (era r d b i)
        (intensity s T (track s μ q T)) (K*log (era r d b i)) := by
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨K,hk,he⟩ := Logbook.quiet_band (mt hc.mp hf)
  obtain ⟨J,hj,hJ⟩ := shift_bound f hk (|log ((factor s r)^2)| + 4*|r.κ|)
  refine ⟨J,hj,?_⟩
  filter_upwards [he,hJ] with i hi hz T ht e he
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  have ht' := b.dated hu
  rw [← hT] at he ⊢
  have hr' := (matrix f h ht' he).quiet (hi _ hu) r.κ
  rw [intensity_at f h ht',era_eq f]
  rw [era_eq f] at hz
  exact ⟨hr'.1,hr'.2.1.trans (by linarith only [hz]),hr'.2.2.1,hr'.2.2.2.trans
    (by linarith only [hz])⟩

end
end Tidal.Tetrad
