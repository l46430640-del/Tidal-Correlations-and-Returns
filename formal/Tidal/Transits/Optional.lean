import Tidal.Transits.Precision
import Tidal.Transits.Retained

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open BianchiIX
variable {E : Set ℝ} {F : ℝ → ℝ} {R L : ℕ → ℝ} {J : ℕ → ℕ}
  {V : ℝ → Particle.Velocity}

def entries (a : Train) (γ : ℝ → ℝ) (V : ℝ → Particle.Velocity) (L : ℕ → ℝ) (k : ℕ) :=
  reading a γ V (L k)-1

theorem embed (hc : Timing.Chain a x J C)
    (ht : ∀ᶠ k in atTop, L k ∈ strip a γ (J k)) :
    ∃ T, Admissible a γ T ∧ ∀ k, T (J k) = L k := by
  let f := Function.extend J L (hit a γ false)
  have he (k : ℕ) : f (J k) = L k := hc.increasing.injective.extend_apply ..
  refine ⟨chooseTime a γ f,choose ?_,fun k => ?_⟩
  · obtain ⟨m,hm⟩ := eventually_atTop.mp ht
    filter_upwards [eventually_ge_atTop (J m)] with i hi hr
    obtain ⟨k,rfl⟩ := Pulse.marked hc hr
    rw [he]
    exact hm k (hc.increasing.le_iff_le.mp hi)
  rw [chooseTime,if_pos (hc.right k),he]

theorem optional (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (h : Path a.o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit)
    (ht : ∀ᶠ k in atTop, L k ∈ strip a γ (J k)) :
    Ranks.Follows x (entries a γ V L) ∧ ∀ b < (2:ℝ),
      ∀ᶠ k in atTop, |entries a γ V L k-gaussMap^[k] x| ≤ exp (-(b*a.T (J k))) := by
  obtain ⟨T,hT,he⟩ := embed hc ht
  have hp := hT.precise ha h hv
  refine ⟨?_,fun b hb => ?_⟩
  · have he' : entries a γ V L = (fun k => (reading a γ V ∘ T) (J k)-1) := by
      funext k; rw [Function.comp_apply,he,entries]
    rw [he']
    exact follows hc hp.accurate
  filter_upwards [hc.increasing.tendsto_atTop.eventually (hp b hb)] with k hk
  rw [Function.comp_apply,he,hc.rank,← sub_sub] at hk
  exact hk

theorem optional_blocks (hc : Timing.Chain a x J C) (ha : Controlled a C)
    (hx : Generic.Standard x) (h : Path a.o γ δ) (hv : ∀ᶠ t in atTop, (V t).unit)
    (ht : ∀ᶠ k in atTop, L k ∈ strip a γ (J k)) :
    Gauss (entries a γ V L) :=
  blocks hx (optional hc ha h hv ht).1

end
end Tidal.Transits
