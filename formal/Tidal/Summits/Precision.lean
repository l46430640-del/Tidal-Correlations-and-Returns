import Tidal.Summits.Recovery
import Tidal.Latitude.Physical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}

variable {T Θ : ℕ → ℝ} {c : Bool}

theorem precise (ha : Controlled a C) (hd : 0 < δ)
    (hθ : ∀ᶠ i in atTop, δ ≤ |sin (Θ i)|)
    (hp : ∀ᶠ i in atTop, Peak a i (T i) (Θ i)) (c : Bool) :
    Latitude.Precise a (fun i => decode c a.o (T i) (Θ i)) := by
  have ht : Tendsto (prev (fun _ => a) id) atTop atTop :=
    a.diverges.comp (tendsto_sub_atTop_nat 1)
  have hw : ∀ᶠ i in atTop, Window a i (T i) C := by
    filter_upwards [Zoom.passages (.of_forall fun _ => ha) (eventually_gt_atTop 0) ht hd hθ,hp]
      with i hi h
    have he := (hi.unique (T i) h.arc).mp ((h.unique h.arc).mpr rfl)
    rw [he]
    exact hi.focus.1.window
  apply Latitude.exponential ha hw
  intro s hu e
  obtain ⟨_,m⟩ := e.base
  exact recovery e m (hw.filter_mono hu) (hp.filter_mono hu) c

/-- A representative on each sweep. Padding by the radial zero
before the peaks are present has no effect on counts. -/
def sample (a : Train) (θ : ℝ) (i : ℕ) :=
  if Peak a i (Zoom.pivot a i θ) θ then Zoom.pivot a i θ else a.z i

def readout (c : Bool) (a : Train) (θ : ℝ) (i : ℕ) :=
  decode c a.o (sample a θ i) θ

theorem inside (a : Train) (θ : ℝ) (i : ℕ) : sample a θ i ∈ arc a i := by
  unfold sample
  split
  · rename_i h
    exact h.arc
  exact contains ..

theorem peak_sample (a : Train) (h : sin θ ≠ 0) :
    ∀ᶠ i in atTop, Peak a i (sample a θ i) θ := by
  filter_upwards [peaks a h] with i hi
  rwa [sample,if_pos hi]

theorem accurate (ha : Controlled a C) (hθ : sin θ ≠ 0) (c : Bool) :
    Latitude.Precise a (readout c a θ) :=
  precise ha (abs_pos.mpr hθ) (.of_forall fun _ => le_rfl) (peak_sample a hθ) c

def events (c : Bool) (o : Orbit) (θ : ℝ) (B : Set ℝ) :=
  {t | IsLocalMax (fun u => U o u θ) t ∧ decode c o t θ ∈ B}

theorem list (a : Train) (hθ : sin θ ≠ 0) (c : Bool) (B : Set ℝ) :
    Latitude.Lists a (sample a θ) (fun i => readout c a θ i ∈ B) (events c a.o θ B) := by
  refine ⟨inside a θ,?_⟩
  filter_upwards [peak_sample a hθ] with i hi
  refine ⟨fun _ => hi.arc.2.lt_of_ne fun he => hi.nz (by rw [he,(top a i).2]),?_⟩
  intro t ht
  rw [events,mem_ofPred_eq,summit hi ht,and_comm]
  exact and_congr_left fun h => by rw [h]; rfl

theorem rate (ha : Controlled a C) (hθ : sin θ ≠ 0) (c : Bool)
    {A : ℝ → ℝ} {B : Set ℝ} (hu : 1 ≤ u) (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v)
    (hw : Polarity.Clocked a (sample a θ) A) :
    Latitude.Frequency (events c a.o θ B) A (6*(log v-log u)/π^2) :=
  (list a hθ c B).frequency hw fun _ h =>
    h.full (accurate ha hθ c).accurate.faithful hu hv hl hh

end
end Tidal.Summits
