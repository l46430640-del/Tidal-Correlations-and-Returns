import Tidal.Tetrad.Calendar
import Tidal.Tetrad.Adjust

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

structure Reading (s : Model) (r : Reference) (μ q : Plane) (b : Logbook A C y)
    (d : ℝ) (i : ℕ) (T D u z : ℝ) (fast : Prop) : Prop where
  width : Span.Indicates u
    (remaining s μ q (announcement r d b i)/remaining s μ q (era r d b i))
  lifetime : |z/remaining s μ q T-1| ≤ exp (-(D*log (era r d b i)))
  next : |z/(elapsed s μ q (era r d b (i+1))-elapsed s μ q T)-1| ≤
    exp (-(D*log (era r d b i)))
  branch : fast ↔ Fast s μ q

include f h hw

theorem instrument (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
    Reading s r μ q b d i T D (Dial.q N) (Dial.time N) (Dial.fast N) := by
  obtain ⟨c,hc⟩ := branch h hw f
  obtain ⟨J,hj,hr⟩ := b.sample_time c (mul_pos two_pos hD)
  have hk := factor_pos s r
  refine ⟨2*(J+1),by positivity,?_⟩
  filter_upwards [hr,b.area_top.eventually (tolerance hk r.κ hj),b.area_top.eventually
    (shift_log r.κ)] with i hi ha hb T ht e he N hn
  obtain ⟨hu,hT⟩ := (band_iff h f.starts.time).mp ht
  rw [← hT] at he
  have hm := matrix f h (b.dated hu) he
  rw [hT] at hm
  obtain ⟨W,hw',he',_⟩ := hm.noise N
  rw [era_eq f] at hn
  obtain ⟨hs,hf⟩ := hi _ hu W (ha _ _ _ _ hm he' hn)
  obtain ⟨hq,ht',hz⟩ := hw'.five
  have hl : exp (-(2*D*log (b.area i))) ≤ exp (-(D*log (era r d b i))) := by
    rw [era_eq f,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hb.2.2.1 hD.le]
  have he := remains f h hw (b.dated hu)
  have hg := gap f h (b.dated hu) (b.bit_pos (i+1)).le
  rw [hT] at he hg
  refine ⟨?_,?_,?_,hz.trans (hf.trans hc)⟩
  · rw [hq,ratio_left f h hw]
    exact hs.1
  · rw [ht',he,div_div_div_cancel_right₀ hk.ne']
    exact hs.2.1.trans hl
  rw [ht',era,hg,div_div_div_cancel_right₀ hk.ne']
  exact hs.2.2.trans hl

theorem instrument_five (hD : 0 < D) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ T ∈ band r d b i, ∀ e, Attached s μ q T e →
    ∀ N, sufficient (reading s μ q T e) N (era r d b i) (K*log (era r d b i)) →
    ∀ R : Readout.Reading, R.From N →
      Reading s r μ q b d i T D (R.decode.phase+1) R.decode.duration R.fast := by
  obtain ⟨K,hk,hr⟩ := instrument f h hw hD
  refine ⟨K,hk,?_⟩
  filter_upwards [hr] with i hi T ht e he N hn R hR
  have hs := hi T ht e he N hn
  have hq := hs.width.range.1
  simp only [hR.regular hq,Readout.decode hq,Five.result,sub_add_cancel]
  exact hs

end
end Tidal.Tetrad
