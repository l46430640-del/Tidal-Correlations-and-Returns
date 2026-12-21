import Tidal.Tetrad.Background
import Tidal.Window.Trigger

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

def announcement (r : Reference) (d : ℝ) (b : Logbook A C y) (i : ℕ) :=
  date r d (b.w.hit (b.j i))

def era (r : Reference) (d : ℝ) (b : Logbook A C y) (i : ℕ) :=
  date r d (b.w.bit i)

def band (r : Reference) (d : ℝ) (b : Logbook A C y) (i : ℕ) :=
  Icc (announcement r d b i) (era r d b i)

def epoch (r : Reference) (d T : ℝ) := r.time T-d

theorem band_iff (h : Radial s r) (hd : 0 ≤ d) :
    T ∈ band r d b i ↔ epoch r d T ∈ b.band i ∧ date r d (epoch r d T) = T := by
  have ha := add_nonneg (b.dated (b.first_in i)) hd
  have hb := add_nonneg (b.dated (b.last_in i)) hd
  constructor
  · intro ht
    obtain ⟨he,hp⟩ := before h ha ht.1
    have hq := (r.order.le_iff_le (r.time_mem T) (h.zero.le.trans hb)).mp (he.trans_le ht.2)
    exact ⟨⟨le_sub_iff_add_le.mpr hp,sub_le_iff_le_add.mpr hq⟩,by rwa [date,epoch,sub_add_cancel]⟩
  rintro ⟨hu,he⟩
  have ht := h.zero.le.trans (add_nonneg (b.dated hu) hd)
  rw [← he]
  exact ⟨r.order.monotoneOn (h.zero.le.trans ha) ht (add_le_add_left hu.1 _),
    r.order.monotoneOn ht (h.zero.le.trans hb) (add_le_add_left hu.2 _)⟩

theorem in_band (ht : t ∈ b.band i) : b.age t ∈ Icc (b.lead i) (b.beat i) :=
  ⟨b.geodesic.strict.monotoneOn (b.dated (b.first_in i)) (b.dated ht) ht.1,
    b.geodesic.strict.monotoneOn (b.dated ht) (b.dated (b.last_in i)) ht.2⟩

include f

theorem era_eq (i : ℕ) : era r d b i = b.area i+r.κ :=
  clock f.starts (b.bit_pos i).le

theorem matrix (h : Radial s r) (ht : 0 ≤ t) (he : Attached s μ q (date r d t) e) :
    Related (factor s r) (b.tide t) (reading s μ q (date r d t) e) := by
  rw [f.matrix ht]
  exact attached h (add_nonneg ht f.starts.time) he

theorem remains (h : Radial s r) (hw : Optical.Travel r.o l) (ht : 0 ≤ t) :
    remaining s μ q (date r d t) = (b.endTime-b.age t)/factor s r := by
  rw [date,remaining_eq h hw (add_nonneg ht f.starts.time),← f.left ht]
  rfl

theorem gap (h : Radial s r) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    elapsed s μ q (date r d u)-elapsed s μ q (date r d t) = (b.age u-b.age t)/factor s r := by
  rw [date,date,elapsed_eq h (add_nonneg ht f.starts.time),elapsed_eq h (add_nonneg hu f.starts.time),
    f.starts.elapsed f.geodesic ht,f.starts.elapsed f.geodesic hu,← sub_div,add_sub_add_right_eq_sub,
    Logbook.age,f.angle,f.velocity]

theorem ratio_left (h : Radial s r) (hw : Optical.Travel r.o l) (i : ℕ) :
    remaining s μ q (announcement r d b i)/remaining s μ q (era r d b i) = b.compression i := by
  rw [announcement,era,remains (t := b.w.hit (b.j i)) f h hw (b.dated (b.first_in i)),remains f h hw (b.bit_pos i).le,
    div_div_div_cancel_right₀ (factor_pos s r).ne']
  rfl

theorem spent (h : Radial s r) (i : ℕ) :
    elapsed s μ q (era r d b i) - elapsed s μ q (announcement r d b i) =
      (b.beat i-b.lead i)/factor s r :=
  gap f h (b.dated (b.first_in i)) (b.bit_pos i).le

theorem share (h : Radial s r) (hw : Optical.Travel r.o l) (i : ℕ) :
    (elapsed s μ q (era r d b i) - elapsed s μ q (announcement r d b i)) /
      remaining s μ q (announcement r d b i) = b.share i := by
  rw [spent f h,announcement,remains (t := b.w.hit (b.j i)) f h hw (b.dated (b.first_in i)),
    div_div_div_cancel_right₀ (factor_pos s r).ne']
  rfl

end
end Tidal.Tetrad
