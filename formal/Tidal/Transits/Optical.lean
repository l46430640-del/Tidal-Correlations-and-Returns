import Tidal.Transits.Stability
import Tidal.Sheets.Implicit

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}
open Sheets

/-- A continuous causal path in the quotient, parametrized by the
radial time. Only a final segment needs to lie away from the poles. -/
structure Path (o : Orbit) (γ : ℝ → ℝ) (δ : ℝ) : Prop where
  margin : 0 < δ
  away : ∀ᶠ t in atTop, δ ≤ |sin (γ t)|
  speed : ∀ᶠ u in atTop, ∀ t ≥ u, |γ t-γ u| ≤ epoch o t-epoch o u

theorem path (hd : 0 < δ) (ha : ∀ᶠ t in atTop, δ ≤ |sin (γ t)|)
    (hv : ∀ᶠ t in atTop, ∃ v, HasDerivAt γ v t ∧ |v| ≤ o.R t) :
    Path o γ δ := by
  refine ⟨hd,ha,?_⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hv.and (eventually_ge_atTop o.a))
  filter_upwards [eventually_ge_atTop A] with u hu t ht
  rw [abs_sub_comm,← neg_sub_neg (epoch o u) (epoch o t)]
  apply Liouville.variation (g := fun t => -epoch o t) ht
  intro v hv
  obtain ⟨⟨_,hx,he⟩,hh⟩ := hA _ (hu.trans hv.1)
  exact ⟨_,_,hx,(depoch hh).neg,by simpa using he⟩

theorem radius (h : Tail o C) :
    Tendsto (epoch o) atTop (𝓝 (Causal.horizon o (o.T o.a))) :=
  (Causal.tends h le_rfl).comp o.T_atTop

namespace Path
variable (p : Path o γ δ)
include p

theorem chords : ∀ᶠ u in atTop, ∀ᶠ t in 𝓝 u,
    |γ t-γ u| ≤ |epoch o t-epoch o u| := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp p.speed
  filter_upwards [eventually_gt_atTop A] with u hu
  filter_upwards [eventually_gt_nhds hu] with t ht
  rcases le_total u t with h|h
  · exact (hA u hu.le t h).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm (epoch ..)]
  exact (hA t ht.le u h).trans (le_abs_self _)

theorem continuous : ∀ᶠ t in atTop, ContinuousAt γ t := by
  filter_upwards [p.chords,eventually_ge_atTop o.a] with t ht ha
  have he := (depoch ha).continuousAt.tendsto.sub_const (epoch o t)
  rw [sub_self] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (by simpa [norm_eq_abs] using ht)
    (by simpa using he.abs)

theorem terminal (h : Tail o C) :
    ∃ x, sin x ≠ 0 ∧ Tendsto γ atTop (𝓝 x) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp p.speed
  have ht := (radius h).const_sub (Causal.horizon o (o.T o.a))
  rw [sub_self] at ht
  obtain ⟨x,hx,_⟩ := Horizon.convergence (A := A) (f := γ) ht fun u hu t htu => by
    simpa only [sub_sub_sub_cancel_left] using hA u hu t htu
  exact ⟨x,abs_pos.mp (p.margin.trans_le
    (ge_of_tendsto (continuous_sin.abs.continuousAt.tendsto.comp hx) p.away)),hx⟩

theorem integrated (a : Train) (ha : a.o = o) (h : Tail o C) :
    Tendsto (fun i => Passage.measured a i γ-Passage.integral (Passage.Q a i))
      atTop (𝓝 0) := by
  subst o
  obtain ⟨x,hx,he⟩ := p.terminal h
  exact Transits.integrated a hx he p.continuous

end Path

end
end Tidal.Transits
