import Tidal.Landing.Series
import Tidal.Generic.Survey

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}
open BianchiIX
open scoped Classical
variable {u v : ℝ}

theorem visit (h : Paired u v) (hu : 0 < r) (hr : r < 1) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ k ≥ N, dist (gaussMap^[k] u) r < ε := by
  obtain ⟨z,hz,hl,hg⟩ := exists_irrational_btwn
    (show r < min 1 (r+ε) from lt_min hr (lt_add_of_pos_right _ he))
  obtain ⟨b,rfl⟩ := exists_gaussCode_of_irrational (show z ∈ Ioo (0:ℝ) 1 from
    ⟨hu.trans hl,(lt_min_iff.mp hg).1⟩) hz
  have hb : gaussCode b ∈ ball r ε := by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]
    linarith only [(lt_min_iff.mp hg).2]
  obtain ⟨n,hn⟩ := exists_gaussCylinder_subset isOpen_ball b hb
  let w := gaussPrefixWord b (n+1)
  have hp := Entropy.mass_pos w
  have ht := (h.2.2 N 0 w.val w.val).eventually_const_lt (mul_pos hp hp)
  obtain ⟨m,hm⟩ := ht.exists
  by_contra! hf
  have hzero (i : ℕ) : gaussMap^[i] (gaussMap^[N] u) ∉ gaussCylinder w.val := by
    intro hi
    have hi' := mem_ball.mp (hn hi)
    rw [← Function.iterate_add_apply] at hi'
    exact (hf _ (Nat.le_add_left N i)).not_gt hi'
  simp [freq,hzero] at hm

theorem sample (h : Paired u v) (hu : 0 < r) (hr : r < 1) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun l => gaussMap^[k l] u) atTop (𝓝 r) := by
  choose k hk ht using fun l : ℕ => visit h hu hr l (by positivity : (0:ℝ) < 1/(l+1:ℝ))
  refine ⟨k,tendsto_atTop_mono hk tendsto_id,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun l => (ht l).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem entrance (e : Timing.Chain a u j C) (h : Paired u v) (hp : 0 < r) (hr : r < 1/4) :
    ∃ k : ℕ → ℕ, Series a (fun l => j (k l)+1) (4*C) r := by
  obtain ⟨k,hk,hk'⟩ := sample h hp (by linarith)
  have hj : Tendsto (fun l => j (k l)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) (e.increasing.tendsto_atTop.comp hk)
  refine ⟨k,e.late,hj,?_,hp,hr⟩
  have hd := tendsto_exp_neg_atTop_nhds_zero.comp
    ((a.diverges.comp hj).const_mul_atTop (by norm_num : (0:ℝ)<3/2))
  have hu : Tendsto (fun l => gaussMap^[k l] u - a.r (j (k l)+1)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) hd
    rw [sub_zero,Real.norm_eq_abs,← e.at_next]
    exact e.late.shadow _
  simpa only [sub_sub_cancel,sub_zero] using hk'.sub hu

end
end Tidal.Landing
