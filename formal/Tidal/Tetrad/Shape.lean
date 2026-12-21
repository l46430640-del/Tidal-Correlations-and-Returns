import Tidal.Tetrad.Pole
import Tidal.Projection.Accuracy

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


open Projection (estimate magnitude Between sparse)

theorem Related.shape (hr : Related K M N) :
    magnitude N = magnitude M ∧ estimate N = estimate M := by
  obtain ⟨hk,e,U,_,hu,rfl⟩ := hr
  change magnitude (Precision.reframe e U _) = _ ∧ estimate (Precision.reframe e U _) = _
  rw [Projection.magnitude_triad hu,Projection.estimate_triad hu,
    Projection.magnitude_scale (scaled_ne hk),Projection.estimate_scale (scaled_ne hk)]
  exact ⟨rfl,rfl⟩

structure Resolved (M N : Mat) (R : Readout.Reading) (ε : ℝ) : Prop where
  actual : Between (magnitude M)
  noisy : Between (magnitude N)
  inferred : Between (sparse R)
  error : |sparse R/magnitude M-1| + |magnitude N/magnitude M-1| ≤ ε

theorem resolved {A B : Mat} {R : Readout.Reading} (hm : Related K A M) (hn : Related K B N)
    (ha : Projection.Accurate A B σ) (hs : σ ≤ ε) (hr : R.From N) (hq : 1 < Dial.q N) :
    Resolved M N R ε := by
  unfold Projection.Accurate Projection.residual at ha
  rw [← hm.shape.1,← hn.shape.1,← hn.shape.2,← Projection.sparse_eq hr hq] at ha
  exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.trans hs⟩

include f h hw

theorem exact_shape :
    ∃ a > (0:ℝ), ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ R : Readout.Reading, R.From (reading s μ q T e) →
      Resolved (reading s μ q T e) (reading s μ q T e) R (exp (-(a*Flux.Xi (era r d b i)))) := by
  obtain ⟨a,ha,hr⟩ := Projection.exact_record b r.κ
  obtain ⟨_,_,hj⟩ := instrument f h hw one_pos
  refine ⟨a,ha,?_⟩
  filter_upwards [hr,hj] with i hi hi' T ht e he R hd
  have hq := (hi' T ht e he _ (Projection.identical ..)).width.range.1
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  rw [← hT] at he
  have hm := matrix f h (b.dated hu) he
  rw [hT] at hm
  rw [era_eq f]
  exact resolved hm hm (hi _ hu) le_rfl hd hq

/-- With the very same tolerance one obtains the two clocks and the
worst-case error coefficient. -/
theorem noisy_shape (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
    ∀ R : Readout.Reading, R.From N →
      Reading s r μ q b d i T D (R.decode.phase+1) R.decode.duration R.fast ∧
      Resolved (reading s μ q T e) N R (exp (-(D*log (era r d b i)))) := by
  obtain ⟨J,hj,hr⟩ := Projection.noisy b (mul_pos two_pos hD)
  obtain ⟨K,hk,hi⟩ := instrument f h hw hD
  refine ⟨max K (2*(J+1)),by positivity,?_⟩
  filter_upwards [hr,hi,b.area_top.eventually (tolerance (factor_pos s r) r.κ hj),
    b.area_top.eventually (shift_log r.κ)] with i ht' hc ha hb T ht e he N hn R hd
  have hl : 0 ≤ log (era r d b i) := by rw [era_eq f]; exact log_nonneg (by linarith [hb.2.1])
  have hs := hc T ht e he N (hn.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hl))
  have hq := hs.width.range.1
  refine ⟨?_,?_⟩
  · rw [propext hd.branch,hd.regular hq,Readout.decode hq,Five.result]
    simpa only [sub_add_cancel] using hs
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  rw [← hT] at he
  have hm := matrix f h (b.dated hu) he
  rw [hT] at hm
  obtain ⟨W,hw',he',_⟩ := hm.noise N
  have hn' := hn.mono (mul_le_mul_of_nonneg_right (le_max_right ..) hl)
  rw [era_eq f] at hn'
  apply resolved hm hw' (ht' _ hu W (ha _ _ _ _ hm he' hn')) _ hd hq
  rw [era_eq f,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hb.2.2.1 hD.le]

end
end Tidal.Tetrad
