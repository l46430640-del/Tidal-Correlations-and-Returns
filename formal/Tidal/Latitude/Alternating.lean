import Tidal.Latitude.Axis
import Tidal.Latitude.Resolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

open Passage
variable {L : Bool → ℝ} {b c : Bool}

/-- Use separate, arbitrary positive reference lengths at the two poles.
Before their levels are reached we fill a finite initial segment with zeros
of the radial coordinate. -/
def sample (a : Train) (L : Bool → ℝ) (i : ℕ) :=
  let x := height (position a i) (L (position a i))
  if Band a i ∧ |x| ≤ Surge.width a i then sectionAt a i x else a.z i

def readout (a : Train) (L : Bool → ℝ) (i : ℕ) :=
  reading a (sample a L i) (direction a i)

theorem localizes (a : Train) (L : Bool → ℝ) (i : ℕ) : sample a L i ∈ arc a i := by
  unfold sample
  dsimp only
  split
  · rename_i h
    exact (h.1.section_spec h.2).1.arc
  exact contains ..

theorem tag (a : Train) (L : Bool → ℝ) (i : ℕ) :
    sense a i (sample a L i) (direction a i) :=
  ⟨(at_pole _).2.trans (oriented a i),(at_pole _).1,localizes ..⟩

def levelBound (L : Bool → ℝ) :=
  max |height false (L false)| |height true (L true)|

theorem bounds (L : Bool → ℝ) (c : Bool) : |height c (L c)| ≤ levelBound L := by
  cases c
  · exact le_max_left ..
  exact le_max_right ..

theorem levels (a : Train) (L : Bool → ℝ) :
    ∀ᶠ i in atTop, Site a i (sample a L i) ∧
      a.o.s (sample a L i) = height (position a i) (L (position a i)) := by
  filter_upwards [bands a,(Surge.tall a).eventually (eventually_ge_atTop (levelBound L))]
    with i hi hl
  have he := (bounds L (position a i)).trans hl
  simp only [sample,if_pos (And.intro hi he)]
  exact hi.section_spec he

theorem recorded (a : Train) (hL : ∀ c, 0 < L c) :
    ∀ᶠ i in atTop, ∀ c θ t, Pole c θ → t ∈ arc a i →
      (Up a.o θ t (L c) ↔ position a i = c ∧ t = sample a L i) := by
  filter_upwards [levels a L] with i hi c θ t hθ ht
  constructor
  · intro hu
    obtain ⟨hc,h⟩ := identifies hθ ht (hL c) hu
    subst c
    have he := Surge.unique hi.1.start hi.1.wide hi.1.size
    exact ⟨rfl,he.unique ⟨ht,h.trans hi.2.symm⟩ ⟨hi.1.arc,rfl⟩⟩
  rintro ⟨rfl,rfl⟩
  exact rises hθ (hL _) hi.1 rfl hi.2

theorem located (ha : Controlled a C) (L : Bool → ℝ) :
    ∀ᶠ i in atTop, Window a i (sample a L i) C := by
  have ht : Tendsto (prev (fun _ => a) id) atTop atTop :=
    a.diverges.comp (tendsto_sub_atTop_nat 1)
  have hw := Zoom.wide (.of_forall fun _ => ha) (eventually_gt_atTop 0) ht
  filter_upwards [hw,levels a L,(Zoom.width_top ht).eventually (eventually_ge_atTop (levelBound L))]
    with i hi hh hb
  apply hi.window hh.1.arc
  rw [Zoom.abs_coordinate,hh.2]
  have h1 := bounds L (position a i)
  change levelBound L ≤ Zoom.width a i at hb
  change _ ≤ 2 * Zoom.width a i
  linarith only [h1,hb,hi.pos]

theorem measured (ha : Controlled a C) (L : Bool → ℝ) : Precise a (readout a L) :=
  precise ha (located ha L) (.of_forall fun i => tag a L i)

theorem spike (ha : Controlled a C) (L : Bool → ℝ) :
    Rapid a (fun i => advance (advance (readout a L i))-readout a L (i+2)) :=
  (measured ha L).accurate.iterate ha 2

end
end Tidal.Latitude
