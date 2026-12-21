import Tidal.Paths.Focusing
import Tidal.Focus.Allowance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

/-- Quantitative focusing in the original coordinates. The hypotheses
on lapse and twist concern only the initial strip, of any chosen width.
The final slice may lie inside or arbitrarily far beyond that strip. -/
theorem Route.Causal.bound {s : Model} {γ : Route} {z : ℝ}
    (h : γ.Causal s a b) (h₀ : k = s.theta (γ.T a,z))
    (hm : ∀ y, k ≤ s.theta (γ.T a,y)) (hd : 0 < d) (hc : 0 < c)
    (he : ∀ t ∈ Icc (γ.T a) (γ.T a+d), ∀ x, k*d*s.N (t,x) ≤ 1 ∧
      c ≤ s.D (t,x)/s.N (t,x)) :
    k*γ.length s a b ≤ 3-d*(√(4+(c/k)^2)-2)/2 := by
  have hs : Focus.Collar s (γ.T a) k d c :=
    ⟨hd,hc,fun t ht x => ⟨(he _ ht x).1,(le_div_iff₀ (s.Npos _)).mp (he _ ht x).2⟩⟩
  have hk := (s.positive_expansion _).trans_eq h₀.symm
  rw [mul_comm,← hs.gap_eq h₀]
  exact (le_div_iff₀ hk).mp (h.limit hs hk hm)

end
end Tidal.Paths
