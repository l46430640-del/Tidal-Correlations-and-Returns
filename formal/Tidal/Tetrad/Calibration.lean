import Tidal.Tetrad.Limit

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

def Estimate (a : Train) (i : ℕ) (ε : ℝ) (M : Mat) :=
  0 < scalar M ∧
    |scalar M-Passage.scalar (Shadow.q a.r i)|+|parameter M-Shadow.q a.r i| ≤ ε

def Tests (M N : Mat) :=
  (scalar M < 3/10 ↔ Optics.balance N < 7/4) ∧
  (scalar M < 1/(9*√2) ↔ Optics.balance N < 7/6)

theorem calibration (h : Radial s r) (f : Later r.o a.o d) (ha : Controlled a C) (hd : 0 < δ)
    (hb : β < 1) : ∀ᶠ i in atTop, ∀ t x v, MotionPeak.Summit a i C t (r.angle x) v →
      ∀ e, Ortho e →
      let M := s.rest (date r d t,x) e
      Estimate a i (exp (-(β*(a.T i+r.κ)))) M ∧
        ∀ y, δ ≤ |sin (r.angle y)| → ∀ u, Passage.Peak a i u (r.angle y) →
          Tests M (s.physical (date r d u,y)) := by
  obtain ⟨η,hη,hη'⟩ := exists_between hb
  filter_upwards [MotionPeak.accurate ha hη',weaken a r.κ hη,MotionPeak.agree ha hd]
    with i hi he hg t x v ht e hh
  have hu := f.start.ge.trans (active ht.arc)
  obtain ⟨hp,_,hd₁,hd₂⟩ := hi _ _ _ ht
  dsimp only
  constructor
  · rw [Estimate,parameter,scalar_eq h f hu x hh]
    exact ⟨hp,(add_le_add hd₂ hd₁).trans ((two_mul _).ge.trans he)⟩
  intro y hy u hr
  rw [Tests,scalar_eq h f hu x hh,ratio h f (f.start.ge.trans (active hr.arc))]
  exact (hg _ _ _ ht).1 _ hy u hr

theorem span (ha : Controlled a C) (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ γ w, Particle.Geodesic a.o γ w →
      (∀ t ∈ arc a i, δ ≤ |sin (γ t)|) → Transits.Span a i γ δ := by
  filter_upwards [Transits.verified ha (half_pos hd),Transits.narrow ha.tail hd,
    eventually_gt_atTop 0] with i hv hn hi γ w hg hx
  have hp {u : ℝ} (hu : u ∈ arc a i) := hg.zero.ge.trans (active hu)
  refine ⟨hd,hi.ne',hv,hx,fun _ ht => (hg.angle _ (hp ht)).continuousAt.continuousWithinAt,?_,hn⟩
  have aux (t u) (ht : t ∈ arc a i) (he : t ≤ u) :
      |γ t-γ u| ≤ Sheets.epoch a.o u-Sheets.epoch a.o t := by
    rw [← neg_sub_neg (Sheets.epoch ..) (Sheets.epoch ..)]
    apply Liouville.variation (g := fun t => -Sheets.epoch a.o t) he
    intro z hz
    obtain ⟨b,hb,he⟩ := MotionPeak.angular hg ((hp ht).trans hz.1)
    exact ⟨b,_,hb,(Sheets.depoch ((active ht).trans hz.1)).neg,by simpa using he⟩
  intro t ht u hu
  rcases le_total t u with he|he
  · exact (aux t u ht he).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (Sheets.epoch ..)]
  exact (aux u t hu he).trans (le_abs_self _)

end
end Tidal.Tetrad
