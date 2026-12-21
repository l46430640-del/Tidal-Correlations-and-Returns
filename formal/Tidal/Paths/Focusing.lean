import Tidal.Paths.Length

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

namespace Route

variable {s : Model} {γ : Route}

theorem Causal.past (h : γ.Causal s a b) :
    Past s a b γ.T γ.x (γ.length s a) := by
  refine ⟨h.order,h.time,h.position,
    h.integrable.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc,?_⟩
  filter_upwards [h.directed,h.integrable.ae_hasDerivAt_integral] with t ht hv hh
  obtain ⟨hd,hs⟩ := ht hh
  refine ⟨hd,γ.vector t,rfl,rfl,?_⟩
  have he : deriv (γ.length s a) t = γ.rate s t :=
    (hv (by rwa [uIcc_of_le h.order]) a left_mem_uIcc).deriv
  rw [he,rate,sq_sqrt (neg_nonneg.mpr hs)]
  exact le_rfl

theorem Causal.limit (h : γ.Causal s a b) (hc : Focus.Collar s (γ.T a) k d c)
    (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (γ.T a,y)) :
    γ.length s a b ≤ (3-Focus.gap k d c)/k := by
  simpa only [length,intervalIntegral.integral_same,sub_zero] using h.past.duration hc hk hm

/-- The actual Lorentzian lengths of all absolutely continuous causal
arcs from the slice have a common strict gap. -/
theorem focusing (s : Model) (A : ℝ) :
    ∃ z ∈ Icc 0 s.P, (∀ y, s.theta (A,z) ≤ s.theta (A,y)) ∧
      ∃ L < 3/s.theta (A,z), ∀ γ : Route, ∀ a b : ℝ,
        γ.T a = A → γ.Causal s a b → γ.length s a b ≤ L := by
  obtain ⟨z,hz,hm,L,hL,hl⟩ := Paths.focusing s A
  refine ⟨z,hz,hm,L,hL,?_⟩
  intro γ a b ha h
  simpa only [length,intervalIntegral.integral_same,sub_zero] using hl a b _ _ _ ha h.past

end Route

end
end Tidal.Paths
