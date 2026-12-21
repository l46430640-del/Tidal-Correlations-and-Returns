import Tidal.Transits.Record
import Tidal.Sensor.Sign

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Letter

theorem first_half (h : Through a i γ δ) (hp : Pass a i γ u) (ht : t ∈ arc a i) (hu : u ≤ t) :
    0 ≤ gauge a i γ t ∧ (gauge a i γ t ≤ (origin a i).mid → 0 ≤ mark a γ t) := by
  obtain ⟨_,_,_,_,hy,_⟩ := h.at_pass hp.1 hp.2
  rcases hu.eq_or_lt with rfl|hl
  · exact ⟨hy.le,fun _ => (Pulse.zero hp.2.1).ge⟩
  exact ⟨(h.strip.lower.forward hp.1 ht hl hy.le).le,fun hv =>
    (Sensor.order h.strip hp.1 ht hy.le hv hl (Pulse.zero hp.2.1).ge).le⟩

theorem second_half (h : Through a i γ δ) (hp : Ended a i γ v) (ht : t ∈ arc a i) (hv : t ≤ v) :
    gauge a i γ t ≤ (origin a i).stop ∧ ((origin a i).mid ≤ gauge a i γ t → 0 ≤ mark a γ t) := by
  obtain ⟨_,_,_,_,hr,⟨_,hy⟩,_⟩ := h.at_end hp.1 hp.2
  rcases hv.eq_or_lt with rfl|hl
  · exact ⟨hy.le,fun _ => (Pulse.zero hp.2.1).ge⟩
  refine ⟨le_of_not_gt fun hw => hy.not_ge
    ((h.reverse hr).upper.forward ht hp.1 hl hw.le).le,fun hq => ?_⟩
  by_contra! hn
  have hh := Sensor.order (h.reverse hr) ht hp.1 hq hy.le hl (neg_nonneg.mpr hn.le)
  exact (Pulse.zero hp.2.1).not_lt (neg_pos.mp hh)

def strip (a : Train) (γ : ℝ → ℝ) (i : ℕ) :=
  Icc (hit a γ false i) (hit a γ true i)

theorem holds (ht : t ∈ strip a γ i) : t ∈ arc a i :=
  ⟨(inside a γ false i).1.trans ht.1,ht.2.trans (inside a γ true i).2⟩

end
end Tidal.Transits
