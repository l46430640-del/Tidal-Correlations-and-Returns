import Tidal.Ranging.Compare
import Tidal.Ranging.Sites

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Transits
variable {γ ψ : ℝ → ℝ}

theorem simultaneous (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∀ {a : Train} {γ : ℝ → ℝ}, Controlled a C → Path a.o γ δ →
      ∀ᶠ i in atTop, ∀ t, observed a γ i t → Reading a i t (γ t) K := by
  obtain ⟨K,hK,A,hA⟩ := Point.report C hd
  refine ⟨K,hK,fun {a γ} ha h => ?_⟩
  filter_upwards [sites ha h,a.diverges.eventually (eventually_ge_atTop A)]
    with i hi hh t ht
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := hi t ht
  have hp : A ≤ p.date := by rw [Point.date,h₁,h₂]; exact hh
  simpa only [h₁,h₂,h₃,h₄] using (hA p hp).read

theorem Reading.date (h : Reading a i t θ K) (hw : Window a i t C) (hr : 1/2 < a.r i) :
    |a.o.T t-a.T i| ≤ 5*(K*log (a.T i)) :=
  (hw.retained hr).trans (mul_le_mul_of_nonneg_left h.drift (by norm_num))

theorem windows (ha : Controlled a C) (h : Path a.o γ δ) :
    ∀ᶠ i in atTop, ∀ t, observed a γ i t → Window a i t C := by
  filter_upwards [sites ha h] with i hi t ht
  obtain ⟨p,h₁,h₂,h₃,_⟩ := hi _ ht
  simpa only [h₁,h₂,h₃] using p.window

/-- Any point of the interval on a second causal path can supply the
reference area time. The loss is polynomial in that time. -/
theorem along (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∀ {a : Train} {γ ψ : ℝ → ℝ}, Controlled a C → Path a.o γ δ → Path a.o ψ δ →
      ∀ᶠ i in atTop, 1/2 < a.r i → ∀ t ∈ strip a γ i, ∀ u ∈ strip a ψ i,
        Calibrated a i t (γ t) (a.o.T u) K := by
  obtain ⟨K,hK,h⟩ := simultaneous C hd
  refine ⟨42*K,by positivity,fun {a γ ψ} ha hγ hψ => ?_⟩
  filter_upwards [h ha hγ,h ha hψ,windows ha hγ,windows ha hψ,
    a.diverges.eventually (eventually_ge_atTop 4),
    a.diverges.eventually (Selection.log_dominated 1 (10*K))]
    with i h₁ h₂ h₃ h₄ ht hx hr t hv u hu
  have he : observed a γ i t := Or.inr ⟨hr,hv⟩
  have he' : observed a ψ i u := Or.inr ⟨hr,hu⟩
  rw [pow_one] at hx
  exact (h₁ _ he).compare hK ht hx ((h₂ _ he').date (h₄ _ he') hr) ((h₁ _ he).date (h₃ _ he) hr)

end
end Tidal.Ranging
