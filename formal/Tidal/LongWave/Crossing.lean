import Tidal.LongWave.Typical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

def constant (C : ℝ) := 2*C + C^2 + 1

theorem elapsed (ha : Active x) (ht : 0 ≤ t) :
    x 0 ≤ flow t x 0 ∧ State.h (flow t x) ≤ State.h x := by
  obtain ⟨o,h0,he⟩ := exists_orbit ha
  rw [path h0 he ht,← he,chart_h (h0.le.trans ht),chart_h h0.le]
  exact ⟨o.T_le h0.le ht,o.h_le h0.le ht⟩

theorem drift (ha : Active x) (hx : 0 ≤ x 0) (hh : State.h x ≤ C) (ht : 0 ≤ t) :
    dist (flow t x) x ≤ constant C*t := by
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖deriv (fun u => flow u x) s‖ ≤ constant C := by
    obtain ⟨h₀,h₁⟩ := elapsed ha hs.1
    have hR : State.R (flow s x) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (hx.trans h₀))
    rw [(dflow x hs.1).deriv]
    apply (State.field_bound _).trans
    have hh' := h₁.trans hh
    have hn := State.hpos (flow s x)
    have hr : 0 < State.R (flow s x) := exp_pos _
    unfold constant
    nlinarith
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (dflow x hs.1).differentiableAt) hb (convex_Icc ..)
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rwa [flow_zero,sub_zero,Real.norm_of_nonneg ht,← dist_eq_norm] at hd

theorem crossing (hh : State.h x ≤ C) (hx : 0 ≤ x 0)
    (ha : 0 < a) (hp : 2*a ≤ x 2) (ht : 0 < t) (hb : constant C*t ≤ a)
    (hs : x 1 ∈ Icc (-a*t) 0) :
    ∃ s ∈ Icc 0 t, flow s x 1 = 0 := by
  have h : Active x := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (by linarith : 0 < x 2)) (sq_nonneg _)
  have hc := (State.hpos x).trans_le hh
  have h₀ (s) (hu : 0 ≤ s) :
      HasDerivAt (fun u => flow u x 1) (flow s x 2) s := hasDerivAt_pi.mp (dflow x hu) 1
  have h₁ := deriv_compare (f := fun s => a*s) (g := fun s => flow s x 1) ht.le (by
    intro s hu
    refine ⟨_,_,(hasDerivAt_id' s).const_mul a,h₀ s hu.1,?_⟩
    have hd := drift h hx hh hu.1
    rw [dist_eq_norm] at hd
    have hw : |flow s x 2-x 2| ≤ a :=
      (norm_le_pi_norm (flow s x-x) 2).trans (hd.trans
        ((mul_le_mul_of_nonneg_left hu.2 (by unfold constant; positivity)).trans hb))
    linarith [(abs_le.mp hw).1])
  rw [flow_zero] at h₁
  exact intermediate_value_Icc (f := fun s => flow s x 1) ht.le
    (fun _ hu => (h₀ _ hu.1).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (flow 0 x 1) (flow t x 1) from
      ⟨by rw [flow_zero]; exact hs.2,by linarith [hs.1]⟩)

end
end Tidal.LongWave
