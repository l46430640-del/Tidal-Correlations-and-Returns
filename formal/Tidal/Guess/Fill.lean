import Tidal.Guess.Sides

open Set Filter Topology Real MeasureTheory
namespace Tidal.Guess
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Spelling
open Subsequence (letter)
open Echo (splitAt)

variable {u : ℕ → Bool} {p k : ℕ} {S : Set ℝ}

abbrev Tags (p : ℕ) (S : Set ℝ) :=
  {w : GaussWords p // ∃ y ∈ S, Base y ∧ word y p = w}

def full (w : Tags p S) := {z | Point z ∧ z ∈ gaussCylinder w.val.val ∧ letter z p = true}

theorem as_cell {y : ℝ} (w : Tags p S) (hw : word y p = w.val) : full w = cell y p := by
  unfold full cell cyl
  rw [hw]

def completion (p : ℕ) (S : Set ℝ) := (⋃ w : Tags p S, full w) ∩ {z | Base z}

theorem inside {z : ℝ} (hz : z ∈ completion p S) :
    ∃ y ∈ S, Base y ∧ z ∈ cell y p := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp hz.1
  obtain ⟨y,hy,hb,h⟩ := w.property
  rw [as_cell w h] at hw
  exact ⟨y,hy,hb,hw⟩

theorem completion_sub (hn : stop u k = p+1) (hs : S ⊆ target u k) :
    completion p S ⊆ target u k := by
  intro z hz
  obtain ⟨y,hy,hb,hc⟩ := inside hz
  have ht := hs hy
  unfold target at ht ⊢
  split at ht
  next h =>
    rw [if_pos h,hn]
    rw [hn] at h ht
    have h₁ : u p = true := by
      have hh := (stopped (h.ge : k ≤ tally u (p+1))).2.2
      rw [hn,Nat.add_sub_cancel] at hh
      exact hh.resolve_left (by omega)
    have ha := same_word.mpr (hc.1.eq_word hc.2.1).symm
    intro i hi
    by_contra he
    have hf : Letter.bits y i ≠ Letter.bits z i := fun hh => he (hh.symm.trans (ht i hi))
    have hu := (Streak.run hb hz.2 ha hf).1 p ⟨by omega,le_rfl⟩
    exact hu (((ht p (by omega)).trans h₁).trans hc.2.2.symm)
  exact False.elim ht

/-- Each cylinder ending at the last one is filled separately.
All preceding bits are then fixed almost everywhere. -/
theorem portion_sum (hn : stop u k = p+1) (hs : S ⊆ target u k)
    (hv : ∀ t ∈ S, t ∈ Fresh.spell u (stop u k+1)) :
    phase S ≤ ENNReal.ofReal (2/3) * phase (completion p S) := by
  let V (w : Tags p S) := {z ∈ full w | letter z (p+1) = u (p+1)}
  have ha : phase S ≤ volume (⋃ w, V w) := by
    refine le_trans (measure_mono_ae ?_) (Measure.restrict_apply_le _ _)
    filter_upwards [base_ae] with y hb hy
    have ht := hs hy
    have hg := hv y hy
    have hj : tally u (stop u k) = k := by
      unfold target at ht
      split at ht
      · assumption
      exact False.elim ht
    have hh := (stopped hj.ge).2.2
    rw [hn,Nat.add_sub_cancel] at hh
    have he := hh.resolve_left (by omega)
    exact mem_iUnion.mpr ⟨⟨word y p,y,hy,hb,rfl⟩,
      ⟨hb.typical.1,hb.typical.1.mem p,(hg p (by omega)).trans he⟩,hg (p+1) (by omega)⟩
  have hd : Pairwise (fun a b : Tags p S => Disjoint (full a) (full b)) :=
    fun a b h => disjoint_left.mpr fun _ hu hv =>
      h (Subtype.ext ((hu.1.eq_word (w := a.val) hu.2.1).symm.trans
        (hv.1.eq_word (w := b.val) hv.2.1)))
  have hm (w : Tags p S) : MeasurableSet (full w) := by
    obtain ⟨y,_,_,hw⟩ := w.property
    rw [as_cell w hw]
    exact cell_meas ..
  have ht : volume (⋃ w : Tags p S, full w) ≤ phase (completion p S) := by
    rw [phase,Measure.restrict_apply' measurableSet_Ioo]
    refine measure_mono_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp base_ae] with z hb hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    exact ⟨⟨hz,hb hw.1.1⟩,hw.1.1⟩
  refine (ha.trans (measure_iUnion_le _)).trans (le_trans ?_ (mul_le_mul_right ht _))
  rw [measure_iUnion hd hm,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  obtain ⟨y,_,_,hw⟩ := w.property
  rw [as_cell w hw]
  refine le_trans (portion (fun _ hz => (as_cell w hw).symm ▸ hz.1) (u (p+1))
    (fun _ hz => hz.2)) ?_
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _

theorem covers (hn : stop u k = p+1) (hk : 2 ≤ k) (hs : S ⊆ target u k) :
    Covers (u 0) S (completion p S) := by
  intro z hz
  obtain ⟨y,hy,hb,hc⟩ := inside hz
  have ht := hs hy
  have hj : tally u (p+1) = k := by
    unfold target at ht
    split at ht
    next hh => rwa [hn] at hh
    exact False.elim ht
  have hi := tally_le u (p+1)
  refine ⟨y,hy,same_side hb.typical.1 hc (by omega) ?_⟩
  intro he
  by_contra! hh
  have hp : p = 1 := by omega
  subst p
  simp only [tally_next,he,Bool.false_eq_true,if_false] at hj
  have hz : tally u 0 = 0 := by simp [tally]
  split at hj <;> omega

end
end Tidal.Guess
