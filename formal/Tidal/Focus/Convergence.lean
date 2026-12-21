import Tidal.Focus.Watch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical

open Weaver Geometry Tidal.Frame Quadrature AreaWave

variable {s : Model} {A d t x b M k : ℝ} {z : Point} {hd : 0 < d} {F : Field}

variable {B : ℝ} {x r w τ : ℝ → ℝ} {v : ℝ → Frame.Vector}

theorem clock_limit (h : StrictMonoOn τ (Ici A))
    (hx : ∀ B > A, τ B - τ A ≤ b) :
    Tendsto τ atTop (𝓝 (limUnder atTop τ)) ∧
    (∀ t ≥ A, τ t < limUnder atTop τ) ∧ limUnder atTop τ - τ A ≤ b := by
  let f : ℝ → ℝ := fun t => τ (max A t)
  have hm : Monotone f := fun x y hxy =>
    h.monotoneOn (le_max_left A x) (le_max_left A y) (max_le_max le_rfl hxy)
  have hb : BddAbove (range f) := by
    refine ⟨b+τ A,?_⟩
    rintro w ⟨x,rfl⟩
    have ht : A < max A x + 1 := lt_add_of_le_of_pos (le_max_left A x) one_pos
    exact (h (le_max_left A x) ht.le (lt_add_one _)).le.trans (sub_le_iff_le_add.mp (hx _ ht))
  have hv : Tendsto τ atTop (𝓝 (⨆ t, f t)) :=
    (tendsto_atTop_ciSup hm hb).congr' ((eventually_ge_atTop A).mono fun t ht => by
      simp only [f,max_eq_right ht])
  rw [hv.limUnder_eq]
  refine ⟨hv,?_,le_of_tendsto (hv.sub_const _) ((eventually_gt_atTop A).mono hx)⟩
  intro t ht
  exact (h ht (ht.trans ((lt_add_one t).le)) (lt_add_one _)).trans_le
    (ge_of_tendsto hv ((eventually_ge_atTop (t+1)).mono fun _ hu =>
      h.monotoneOn (ht.trans ((lt_add_one t).le))
        ((ht.trans ((lt_add_one t).le)).trans hu) hu))

theorem Watch.lifetime (h : StrictMonoOn τ (Ici A))
    (hx : ∀ B > A, Watch s A B x τ r w) {c : ℝ}
    (hc : Collar s A k b c) (hk : 0 < k) (hm : ∀ y, k ≤ s.theta (A,y)) :
    Tendsto τ atTop (𝓝 (limUnder atTop τ)) ∧
    (∀ t ≥ A, τ t < limUnder atTop τ) ∧ limUnder atTop τ - τ A ≤ (3-gap k b c)/k :=
  clock_limit h fun B hB => (hx B hB).duration hB hc hk hm

end
end Tidal.Focus
