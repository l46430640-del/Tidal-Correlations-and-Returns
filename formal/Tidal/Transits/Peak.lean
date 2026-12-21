import Tidal.Transits.Axial
import Tidal.Summits.Clocks
import Tidal.Summits.Threshold

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage

def peak (a : Train) (γ : ℝ → ℝ) (i : ℕ) :=
  if h : ∃ t, Peak a i t (γ t) then h.choose else a.z i

theorem in_arc (a : Train) (γ : ℝ → ℝ) (i : ℕ) : peak a γ i ∈ arc a i := by
  unfold peak
  split
  · rename_i h
    exact h.choose_spec.arc
  exact contains ..

def summits (o : Orbit) (γ : ℝ → ℝ) (t : ℝ) :=
  IsLocalMax (fun u => U o u (γ t)) t

theorem peaks (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, Peak a i (peak a γ i) (γ (peak a γ i)) ∧
      peak a γ i < hit a γ false i ∧
      ∀ t ∈ arc a i, (summits a.o γ t ↔ t = peak a γ i) ∧
        (tilt (a.o.s t) (γ t) = 0 ↔ t = peak a γ i) := by
  filter_upwards [spans h ha,uniformly a h.margin] with i hi hu
  have he (t : ℝ) (ht : t ∈ arc a i) :
      Peak a i t (γ t) ↔ gauge a i γ t = 0 :=
    (peak_iff (hu _ (hi.stays _ ht)) ht).trans gauge_zero.symm
  have hz := hi.crossing_zero
  have hp : ∃ t, Peak a i t (γ t) := by
    obtain ⟨t,ht,hh⟩ := hz.exists
    exact ⟨t,(he _ ht).mpr hh⟩
  have hh : Peak a i (peak a γ i) (γ (peak a γ i)) := by
    rw [peak,dif_pos hp]; exact hp.choose_spec
  have hx := (he _ hh.arc).mp hh
  refine ⟨hh,hi.before hh,fun t ht => ?_⟩
  have hs := hu _ (hi.stays _ ht)
  have hc : summits a.o γ t ↔ Peak a i t (γ t) :=
    ⟨fun hm => Eq.mp (congrArg (fun v => Peak a i v (γ t)) ((summit hs ht).mp hm).symm) hs,
      fun H => (summit H ht).mpr rfl⟩
  have hv : gauge a i γ t = 0 ↔ t = peak a γ i :=
    ⟨fun h => hz.unique ⟨ht,h⟩ ⟨hh.arc,hx⟩,fun he => he.symm ▸ hx⟩
  exact ⟨hc.trans ((he _ ht).trans hv),gauge_zero.symm.trans hv⟩

def peakValue (a : Train) (γ : ℝ → ℝ) (b : Bool) (t : ℝ) :=
  Summits.decode b a.o t (γ t)

theorem precise (ha : Controlled a C) (h : Path a.o γ δ) (b : Bool) :
    Latitude.Precise a (fun i => peakValue a γ b (peak a γ i)) :=
  Summits.precise ha h.margin ((Passage.later tendsto_id (.of_forall (in_arc a γ))).eventually
    h.away) ((peaks ha h).mono fun _ hi => hi.1) b

end
end Tidal.Transits
