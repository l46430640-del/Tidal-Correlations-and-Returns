import Tidal.Scale.Supply
import Tidal.Rival.Steps
import Mathlib.Analysis.BoundedVariation

open Set Filter Topology Real MeasureTheory
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {A σ l d η : ℝ} {S : Set ℝ} {f : ℝ → ℝ}

/-- A single scale factor works for every pair of retained increments,
including the unperturbed point. -/
def Similar (f : ℝ → ℝ) (l d η : ℝ) (D : Set ℝ) :=
  ∀ u ∈ insert (0:ℝ) D, ∀ v ∈ insert (0:ℝ) D,
    d*|u-v| ≤ |f (l+u)-f (l+v)| ∧ |f (l+u)-f (l+v)| ≤ (1+η)*d*|u-v|

theorem Similar.subset {D E : Set ℝ} (h : Similar f l d η D) (he : E ⊆ D) :
    Similar f l d η E :=
  fun u hu v hv => h u (insert_subset_insert he hu) v (insert_subset_insert he hv)

/-- On a set of changes of density one the chart loses an arbitrarily
small factor in relative length, even on nonmeasurable subsets. -/
theorem Calibrated.similar (h : Calibrated A σ S f) (hm : MeasurableSet S) (he : 0 < η) :
    ∀ᵐ l ∂volume.restrict S, ∃ d ≥ (1:ℝ), ∃ D, RightFull D ∧ Similar f l d η D := by
  have hf : LipschitzOnWith (6:ℝ).toNNReal f S := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by norm_num)]
    exact (h.bounds hb ha).2
  obtain ⟨F,hF,hg⟩ := hf.extend_real
  let r (n : ℕ) := 1/(n+1:ℝ)
  let W (q : ℚ) (n : ℕ) := S ∩ ⋂ y : ℝ, {x | r n ≤ |y-x| ∨
    (q:ℝ)*|y-x| ≤ |F y-F x| ∧ |F y-F x| ≤ (q+η)*|y-x|}
  have hc (q n) : MeasurableSet (W q n) := by
    apply hm.inter
    apply IsClosed.measurableSet
    refine isClosed_iInter fun y => ?_
    rw [ofPred_or,ofPred_and]
    refine IsClosed.union ?_ (IsClosed.inter ?_ ?_)
    all_goals apply isClosed_le <;> have := hF.continuous <;> fun_prop
  have hr (q n) := (ae_restrict_iff' (hc q n)).mp
    (right_fibres (hc q n) (P := fun _ _ => True)
      (.of_forall fun _ => .of_forall fun _ => trivial))
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hF.ae_differentiableAt_real,
    ae_restrict_of_ae (ae_all_iff.mpr fun q => ae_all_iff.mpr (hr q))] with x hx hd hw
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self |deriv F x| he)
  have ht := hd.hasDerivAt.tendsto_slope.abs.eventually
    (Ioo_mem_nhds hq' (show |deriv F x| < q+η by linarith))
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhdsWithin_iff.mp ht
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const ha).exists
  have hp : 0 < r n := by unfold r; positivity
  have hx' : x ∈ W q n := by
    refine ⟨hx,mem_iInter.mpr fun y => ?_⟩
    rcases le_or_gt (r n) |y-x| with hy|hy
    · exact .inl hy
    by_cases hv : y = x
    · right; simp [hv]
    have hi : |slope F x y| ∈ Ioo (q:ℝ) (q+η) :=
      hb (show y ∈ Metric.ball x a ∩ {x}ᶜ from
        ⟨by rw [Metric.mem_ball,Real.dist_eq]; exact hy.trans_le hn,hv⟩)
    rw [slope_def_field,abs_div] at hi
    have hz := abs_pos.mpr (sub_ne_zero.mpr hv)
    exact .inr ⟨((lt_div_iff₀ hz).mp hi.1).le,((div_lt_iff₀ hz).mp hi.2).le⟩
  obtain ⟨_,D,_,hD,hu,hv⟩ := hw q n hx'
  let V := {u ∈ D | u < r n}
  let d := max 1 (q:ℝ)
  have hd : 1 ≤ d := le_max_left ..
  refine ⟨d,hd,V,Rival.cut hu ((eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds),?_⟩
  have hi (u) (ht : u ∈ insert (0:ℝ) V) : x+u ∈ W q n ∧ 0 ≤ u ∧ u < r n := by
    rcases ht with rfl|ht
    · simpa using And.intro hx' hp
    exact ⟨(hv _ ht.1).1,(show 0 < u from hD ht.1).le,ht.2⟩
  intro u hu v hv
  obtain ⟨h₁,h₂,h₃⟩ := hi _ hu
  obtain ⟨h₄,h₅,h₆⟩ := hi _ hv
  have hh := Or.resolve_left (mem_iInter.mp h₄.2 (x+u))
    (show ¬ r n ≤ |x+u-(x+v)| by
      rw [add_sub_add_left_eq_sub]
      exact not_le.mpr (abs_lt.mpr ⟨by linarith,by linarith⟩))
  rw [add_sub_add_left_eq_sub,← hg h₁.1,← hg h₄.1] at hh
  have hm := (h.bounds h₄.1 h₁.1).1
  rw [add_sub_add_left_eq_sub] at hm
  constructor
  · unfold d
    rcases max_choice 1 (q:ℝ) with he|he <;> rw [he]
    · linarith [abs_nonneg (u-v)]
    exact hh.1
  exact hh.2.trans (mul_le_mul_of_nonneg_right (by
    nlinarith only [hd,he,show (q:ℝ) ≤ d from le_max_right ..]) (abs_nonneg _))

end
end Tidal.Scale
