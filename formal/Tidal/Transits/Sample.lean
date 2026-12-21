import Tidal.Transits.Chords

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

variable {T : ℕ → ℝ}

def Admissible (a : Train) (γ : ℝ → ℝ) (T : ℕ → ℝ) :=
  ∀ᶠ i in atTop, (1/2 < a.r i → T i ∈ strip a γ i) ∧
    (a.r i ≤ 1/2 → T i = hit a γ false i)

theorem Admissible.ready (hT : Admissible a γ T) (ha : Controlled a C)
    (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, Window a i (T i) C ∧
      Pulse.zone (origin a i) (body a γ (T i)) ∧ 0 ≤ signal (body a γ (T i)) := by
  filter_upwards [hT,spans h ha,localize ha h] with i ht hi hh
  have hp := hi.negative
  have hl := hh _ hp.1 (.inl hp.2)
  rcases le_or_gt (a.r i) (1/2) with hr|hr
  · rw [ht.2 hr]
    exact ⟨hl,hi.initial⟩
  have he := hi.positive hr
  have hu := hh _ he.1 (.inr he.2)
  refine ⟨?_,hi.sandwich hr (ht.1 hr)⟩
  rcases le_total (T i) (a.z i) with he'|he'
  · exact hl.segment (mem_uIcc.mpr (Or.inr ⟨(ht.1 hr).1,he'⟩))
  exact hu.segment (mem_uIcc.mpr (Or.inl ⟨he',(ht.1 hr).2⟩))

def chooseTime (a : Train) (γ : ℝ → ℝ) (T : ℕ → ℝ) (i : ℕ) :=
  if 1/2 < a.r i then T i else hit a γ false i

theorem choose (hT : ∀ᶠ i in atTop, 1/2 < a.r i → T i ∈ strip a γ i) :
    Admissible a γ (chooseTime a γ T) := by
  filter_upwards [hT] with i hi
  exact ⟨fun hr => by rw [chooseTime,if_pos hr]; exact hi hr,
    fun hr => if_neg (not_lt.mpr hr)⟩

end
end Tidal.Transits
