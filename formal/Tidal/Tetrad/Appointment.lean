import Tidal.Tetrad.Instrument
import Tidal.Dial.Capture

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

def Appointment (s : Model) (μ q : Plane) (a b w : ℝ) :=
  0 < w ∧ ∀ u, |u-w| ≤ w/4 →
    let L := elapsed s μ q b-elapsed s μ q a
    L/10 < u ∧ u < 4*L/5 ∧ ∃! T, T ∈ Ioo a b ∧ elapsed s μ q T-elapsed s μ q a = u

theorem appoint {a b w : ℝ} (ha : s.A ≤ a) (hab : a < b)
    (hp : 0 < w ∧ ∀ u, |u-w| ≤ w/4 →
      (elapsed s μ q b-elapsed s μ q a)/10 < u ∧ u < 4*(elapsed s μ q b-elapsed s μ q a)/5) :
    Appointment s μ q a b w := by
  have hg := FreeFall.free s μ q
  have hm : StrictMonoOn (elapsed s μ q) (Ici s.A) := hg.strict
  have h₀ := hm ha (ha.trans hab.le) hab
  refine ⟨hp.1,fun u hu => ?_⟩
  obtain ⟨hl,hr⟩ := hp.2 u hu
  have hc : ContinuousOn (elapsed s μ q) (Icc a b) := fun t ht =>
    (hg.delapsed (ha.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨T,hT,he⟩ := intermediate_value_Icc hab.le hc
    (show u+elapsed s μ q a ∈ Icc (elapsed s μ q a) (elapsed s μ q b) from
      ⟨by linarith only [h₀,hl],by linarith only [h₀,hr]⟩)
  have ht := ha.trans hT.1
  refine ⟨hl,hr,T,⟨⟨(hm.lt_iff_lt ha ht).mp ?_,(hm.lt_iff_lt ht (ha.trans hab.le)).mp ?_⟩,
    sub_eq_iff_eq_add.mpr he⟩,?_⟩
  · linarith only [he,hl,h₀]
  · linarith only [he,hr,h₀]
  exact fun _ hx => hm.injOn (ha.trans hx.1.1.le) ht ((sub_eq_iff_eq_add.mp hx.2).trans he.symm)

include f h

theorem ordered (i : ℕ) :
    s.A ≤ announcement r d b i ∧ announcement r d b i < era r d b i := by
  have ha := add_nonneg (b.dated (b.first_in i)) f.starts.time
  have hb := add_nonneg (b.dated (b.last_in i)) f.starts.time
  exact ⟨h.after ha,r.order (h.zero.le.trans ha) (h.zero.le.trans hb)
    (add_lt_add_left (b.ordered i) _)⟩

theorem reschedule (i : ℕ) (z : ℝ) (hw : 0 < z ∧ ∀ u, |u-z| ≤ z/4 →
    (b.beat i-b.lead i)/10 < u ∧ u < 4*(b.beat i-b.lead i)/5) :
    Appointment s μ q (announcement r d b i) (era r d b i) (z/factor s r) := by
  obtain ⟨ha,hb⟩ := ordered f h i
  have hk := factor_pos s r
  refine appoint ha hb ⟨div_pos hw.1 hk,fun u hu => ?_⟩
  have hx := hw.2 (u*factor s r) (by
    rw [div_right_comm] at hu
    rw [← mul_div_cancel_right₀ u hk.ne',← sub_div,abs_div,abs_of_pos hk,div_le_div_iff_of_pos_right hk] at hu
    exact hu)
  rw [spent f h,div_right_comm _ (factor s r),div_lt_iff₀ hk,← mul_div_assoc,
    div_right_comm _ (factor s r),lt_div_iff₀ hk]
  exact hx

theorem trigger :
    ∀ᶠ i in atTop, ∀ e, Attached s μ q (announcement r d b i) e →
      let M := reading s μ q (announcement r d b i) e
      Appointment s μ q (announcement r d b i) (era r d b i)
        (Span.target (Spectral.recover (special M)) (Rest.time M)) := by
  obtain ⟨g,p⟩ := realize b
  filter_upwards [p.trigger (Axes.standard b)] with i hi e he
  have hu := b.dated (b.first_in i)
  have hm := matrix f h hu he
  have hv : (Axes.standard b).weyl g (b.lead i) = b.tide ((b.w.hit ∘ b.j) i) := weyl p hu
  have hx : Spectral.recover (special (reading s μ q (announcement r d b i) e)) =
      (Axes.standard b).announced g i := by
    rw [Axes.announced,Axes.signal,hv]
    have h₁ : (special (reading s μ q (announcement r d b i) e)).re =
        (special (b.tide ((b.w.hit ∘ b.j) i))).re := hm.parts.1
    simp only [Spectral.recover,h₁]
  dsimp only
  rw [hx]
  have hr := reschedule f h i _ hi
  rw [Axes.waitTime,hv] at hr
  have ht : Rest.time (reading s μ q (announcement r d b i) e) =
      Rest.time (b.tide ((b.w.hit ∘ b.j) i))/factor s r := hm.dials.2
  rw [ht,Span.target,← mul_div_assoc,div_right_comm]
  exact hr

theorem noisy_trigger (B : ℝ) :
    ∀ᶠ i in atTop, ∀ e, Attached s μ q (announcement r d b i) e →
      ∀ N, Optics.weight (reading s μ q (announcement r d b i) e-N) ≤ B →
      Appointment s μ q (announcement r d b i) (era r d b i) (Letter.wait N) := by
  obtain ⟨g,p⟩ := realize b
  have hk := sq_pos_of_pos (factor_pos s r)
  filter_upwards [p.noisy_trigger (B/factor s r^2)] with i hi e he N hn
  have hu := b.dated (b.first_in i)
  have hm := matrix f h hu he
  obtain ⟨W,hw,hd,_⟩ := hm.noise N
  have hW : Optics.weight ((Axes.standard b).weyl g (b.lead i)-W) ≤ B/factor s r^2 := by
    rw [le_div_iff₀ hk,mul_comm,show (Axes.standard b).weyl g (b.lead i) =
      b.tide ((b.w.hit ∘ b.j) i) from weyl p hu,← hd]
    exact hn
  rw [Letter.wait,hw.five.1,hw.five.2.1,Span.target,← mul_div_assoc,div_right_comm]
  exact reschedule f h i _ (hi _ W hW)

end
end Tidal.Tetrad
