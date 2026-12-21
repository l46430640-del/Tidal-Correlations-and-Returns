import Tidal.Isolation.Area
import Tidal.Isolation.Crossings

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Isolation
noncomputable section
open scoped NNReal

open scoped Classical ContDiff
open Volterra
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Tidal.Frame Geometry Replica Transport Tetrad
open Pilot (Plane)
open FreeFall (track)
open Generic
variable {s : Model} {r : Reference} {A C d y T t : ℝ}
    {b : Letter.Logbook A C y} {μ q : Plane} {x : ℝ}

def Touches (s : Model) (μ q : Plane) (T : ℝ) :=
  ∃ e, Attached s μ q T e ∧ (Tides.special (reading s μ q T e)).im = 0

theorem contacts_on (h : Radial s r)
    (f : Excerpt r.o (Tetrad.angle s r μ q) (velocity s r μ q) d b) (T : ℝ) :
    {t ∈ Icc s.A T | Touches s μ q t}.Finite := by
  apply carry h (fun _ ht => ht.1) (U := {t |
    (Generic.index r.o (Tetrad.angle s r μ q) (velocity s r μ q) t).im = 0}) (crossings f)
  rintro t ht ⟨_,e,he,hr⟩
  exact (attached h ht.le he).parts.2.1.mp hr

theorem visible (h : Radial s r) (hs : Survey r.o C)
    (hp : Real.sin (r.angle (endPlane s μ q 0)) ≠ 0) (T : ℝ) :
    {t ∈ Icc s.A T | Touches s μ q t}.Finite := by
  obtain ⟨_,_,_,_,_,_,f,_⟩ := away h hs hp 0
  exact contacts_on h f T

theorem local_finiteness (h : Radial s r) (hs : Survey r.o C) (μ : Plane) :
    ∀ᵐ q ∂volume, ∀ T, {t ∈ Icc s.A T |
      IsLocalExtr (Tetrad.size s (track s μ q)) t ∨ Touches s μ q t}.Finite := by
  filter_upwards [plane h hs μ] with q hq T
  obtain ⟨_,_,_,_,_,_,f,_⟩ := hq.2.2 0
  exact (((observers h μ q T).1).union (contacts_on h f T)).subset fun t ht =>
    ht.2.imp (fun he => ⟨ht.1,he⟩) (fun he => ⟨ht.1,he⟩)

end
end Tidal.Isolation
