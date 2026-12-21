import Tidal.LongCurve.Protect

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}

/-- At a single late area the regular data form a smooth curve with a
nonzero first variation of the spatial gradient. The marked metrics
converge on every compact regular strip. The exceptional amplitude
length on (0,h) can be made O(h^k) for any prescribed k. -/
theorem curve (hg : Branch P g) (hd : 0 < d) (hp : 4*d < P) (A : ℝ) (k : ℕ) :
    ∃ E ≥ A, ∃ m : ℕ, 2 ≤ m ∧ ∀ᵐ v ∂volume, ∃ Y, Family P E d m g v Y ∧
      (∀ x, ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => full (Y z.1) (E,z.2)) (0,x)) ∧
      (∀ x ∈ Ioo d (P-d), HasDerivAt (fun ε => deriv (fun y => (Y ε).q (E,y)) x)
        (exp (-g.f (E,0))*momentum g E) 0) ∧ 0 < exp (-g.f (E,0))*momentum g E ∧
      (∀ Ξ > 0, ∀ b, Regularity.Start P b → Marked.Converges (𝓝 0) A Ξ b Y g) ∧
      Plenty k (fun ε => ∃ X, Split P A d g X (Y ε)) := by
  obtain ⟨α,β,hβ⟩ := hg.roots
  obtain ⟨E,hE,a,b,C,m,hm,h₁,h₂,hs⟩ := slice hg hd β A k
  have hP : 0 < P := by linarith
  refine ⟨E,hE,m,hm,?_⟩
  filter_upwards [hs] with v hv
  obtain ⟨Y,q⟩ := family hg hP hd hm E v
  exact ⟨Y,q,q.regular hg hd hp,fun _ hx => q.variation hd hm hx,mul_pos (exp_pos _) (hg.p_pos E),
    fun _ hΞ _ hb => Marked.geometry hP hΞ hg.toSolution hb q.solutions (q.approaches hg hP hm A),
    q.protects hg hd hp hm hE hβ h₁ h₂ hv⟩

end
end Tidal.LongCurve
