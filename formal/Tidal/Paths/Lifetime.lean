import Tidal.Paths.Approximation
import Tidal.Focus.Convergence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

variable {s : Model} {d : ℝ}

theorem Past.duration (h : Past s a b T x τ)
    (hc : Focus.Collar s (T a) k d c) (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (T a,y)) :
    τ b - τ a ≤ (3-Focus.gap k d c)/k := by
  have ha := left_mem_Icc.mpr h.order
  have hb := right_mem_Icc.mpr h.order
  rcases (h.mono ha hb h.order).eq_or_lt with he|he
  · rw [(h.same ha hb he).2,sub_self]
    exact div_nonneg (by linarith only [show Focus.gap k d c ≤ 1 from min_le_left ..]) hk.le
  obtain ⟨_,_,σ,hg,hσ⟩ := h.graph
  rw [← (hσ b hb).2,← (hσ a ha).2]
  exact hg.duration he hc hk hm

theorem focusing (s : Model) (A : ℝ) :
    ∃ z ∈ Icc 0 s.P, (∀ y, s.theta (A,z) ≤ s.theta (A,y)) ∧
      ∃ L < 3/s.theta (A,z), ∀ a b T x τ, T a = A →
        Past s a b T x τ → τ b - τ a ≤ L := by
  obtain ⟨z,hz,hk,hm⟩ := Focus.minimum s A
  obtain ⟨d,c,hc⟩ := Focus.collar s A hk
  refine ⟨z,hz,hm,_,div_lt_div_of_pos_right (sub_lt_self _ (Focus.gap_pos hc hk)) hk,?_⟩
  rintro a b T x τ rfl h
  exact h.duration hc hk hm

theorem lifetime (h : ∀ b > a, Past s a b T x τ)
    (hm : StrictMonoOn τ (Ici a)) :
    Tendsto τ atTop (𝓝 (limUnder atTop τ)) ∧
    (∀ t ≥ a, τ t < limUnder atTop τ) ∧ ∀ y, (∀ z, s.theta (T a,y) ≤ s.theta (T a,z)) →
      limUnder atTop τ - τ a < 3/s.theta (T a,y) := by
  obtain ⟨z,_,hz,L,hL,hb⟩ := focusing s (T a)
  obtain ⟨ht,hu,hv⟩ := Focus.clock_limit hm (fun b h' => hb a b T x τ rfl (h b h'))
  refine ⟨ht,hu,fun y hy => ?_⟩
  rw [le_antisymm (hy z) (hz y)]
  exact hv.trans_lt hL

end
end Tidal.Paths
