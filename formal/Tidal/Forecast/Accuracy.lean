import Tidal.Ranging.Curves
import Tidal.Tube.Relative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Forecast
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Particle
open Transits Spectral
open scoped Classical
variable {o : Orbit} {a : Train} {γ ψ : ℝ → ℝ} {x C A B K δ t u ε y m : ℝ}
    {i k : ℕ} {J : ℕ → ℕ}

def margin (K u : ℝ) := exp (K*log u-2*u)

/-- A single reference date on a possibly different trajectory controls
both real heights and every observation between the two cuts. -/
structure Band (a : Train) (γ : ℝ → ℝ) (i : ℕ) (T K : ℝ) : Prop where
  high : 10 ≤ T
  real : ∀ t ∈ strip a γ i, event (body a γ t) →
    |discrepancy (body a γ t) (q a.r i)| ≤ margin K T
  ratio : ∀ t ∈ strip a γ i, ∀ V : Velocity, V.unit →
    let W := Boost.rest (body a γ t) (lapse a.o t (γ t)) V
    Letter.Tilt.spread (S (body a γ t)) = Spectral.ratio W ∧
    |Spectral.ratio W-q a.r i| ≤ margin K T

theorem accuracy (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∀ {a : Train} {γ ψ : ℝ → ℝ}, Controlled a C →
      Path a.o γ δ → Path a.o ψ δ →
      ∀ᶠ i in atTop, 1/2 < a.r i → ∀ u ∈ strip a ψ i, Band a γ i (a.o.T u) K := by
  obtain ⟨D,hD,hr⟩ := Ranging.simultaneous C hd
  obtain ⟨B,hB,L,hL⟩ := Sharp.polynomial C hd
  let K := D+B
  have hk : 0 < K := add_pos hD hB
  refine ⟨42*K,by positivity,fun {a γ ψ} h hγ hψ => ?_⟩
  filter_upwards [hr h hγ,hr h hψ,Ranging.windows h hγ,Ranging.windows h hψ,
    spans hγ h,a.diverges.eventually (eventually_ge_atTop 20),
    a.diverges.eventually (Selection.log_dominated 1 (10*K)),
    (a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually (eventually_ge_atTop L)]
    with i hx hy h₁ h₂ hs ht hc hl hi u hu
  have hv : Ranging.observed a ψ i u := .inr ⟨hi,hu⟩
  have hp : 0 ≤ log (a.T i) := log_nonneg (by linarith)
  rw [pow_one] at hc
  have he : |a.o.T u-a.T i| ≤ 5*(K*log (a.T i)) :=
    ((hy u hv).date (h₂ u hv) hi).trans (by unfold K; gcongr; linarith)
  have hf (t : ℝ) (hh : t ∈ strip a γ i) :
      K*log (a.T i)-2*min (a.T i) (a.o.T t) ≤ 42*K*log (a.o.T u)-2*a.o.T u := by
    have hw : Ranging.observed a γ i t := .inr ⟨hi,hh⟩
    exact (Ranging.clocks hk (by linarith) hc he (((hx _ hw).date (h₁ _ hw) hi).trans
      (by unfold K; gcongr; linarith))).2
  refine ⟨by linarith only [ht,hc,(abs_le.mp he).1],?_,?_⟩
  · intro t hh he'
    let r : Scan C δ := ⟨a,i,h,t,γ t,holds hh,hs.stays _ (holds hh)⟩
    have hm := (hL r hl he').2
    have hn : 0 ≤ Sharp.error (origin a i) r.pose (q a.r i) (recover (S r.pose)) := by
      unfold Sharp.error; positivity
    apply ((le_add_of_nonneg_left (abs_nonneg _)).trans
      ((le_add_of_nonneg_left hn).trans hm)).trans
    exact exp_le_exp.mpr ((sub_le_sub
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hp) le_rfl).trans (hf _ hh))
  intro t hh V hV
  obtain ⟨h₀,hm,_⟩ := (hx t (.inr ⟨hi,hh⟩)).all V hV
  exact ⟨h₀,hm.trans (exp_le_exp.mpr ((sub_le_sub
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) hp) le_rfl).trans (hf _ hh)))⟩

end
end Tidal.Forecast
