import Tidal.Balance.Word
import Tidal.Balance.Lift
import Tidal.Balance.Power

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

open Fluctuation (mark)
open Spelling (threshold)
open Subsequence (firstYes)

/-- The three unresolved continuations are 1, 00 and 01. -/
def pair (b : Bool) := prepend false (color b)

variable {v : ℕ → Bool} {f : ℝ → ℝ} {p a b : ℝ} {n : ℕ}

theorem pair_meas (b : Bool) : MeasurableSet (pair b) :=
  measurable _ (color_meas _)

theorem ray_first (hp : p ∈ I) :
    load (ray p) (prepend true univ) = 1/(2+median+p) := by
  have he : stroke 1 = prepend true univ := by
    ext x
    rw [stroke,Fresh.cons]
    simp [spell,prepend,Spelling.alternating]
  have hi := base_score hp
  rw [convert_score (stroke_meas _),div_left_inj' (by positivity : (2:ℝ)*log 2 ≠ 0),he] at hi
  have := hp.1
  have := mark.1
  rw [hi,← mark.2.2]
  field_simp

theorem width (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    phase.real (Ioo a b) = b-a := by
  rw [measureReal_def,phase,Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb),Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith)]

theorem color_width : phase.real (color true) = median := by
  have he : color true = Iio median := by ext; simp [color,bit]
  rw [he,measureReal_def,phase,Measure.restrict_apply' measurableSet_Ioo,
    show Iio median ∩ J = Ioo 0 median by
      ext x
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans mark.2.1⟩⟩,
    Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal mark.1.le]

theorem first_share (hp : p ∈ I) :
    load (ray p) (prepend true (color true)) ∈
      Icc (0.335*load (ray p) (prepend true univ))
          (0.415*load (ray p) (prepend true univ)) := by
  have hm := threshold.1.1
  have hn := threshold.1.2
  have ha := hp.1
  have hb := mark.1
  have hs (x) (hx : x ∈ J) (hv : x ∈ color true) :
      lift (ray p) x ∈ Icc (1/(2.9743+p)) (1/(2.5+p)) := by
    have ht : x < median := of_decide_eq_true hv
    have he : start x = 3+x := by norm_num [start,firstYes,ht.le]
    rw [lift_ray hp hx,he]
    have hi := coarse (show 2 ≤ 3+x+p by linarith [hx.1])
    exact ⟨le_trans (one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith)) hi.1,
      hi.2.trans (one_div_le_one_div_of_le (by positivity) (by linarith [hx.1]))⟩
  have hi := (ray_law hp).lift
  have hl := hi.lower (color_meas true) (fun x hx hv => (hs x hx hv).1)
  have hu := hi.upper (color_meas true) (fun x hx hv => (hs x hx hv).2)
  rw [color_width] at hl hu
  rw [transfer (ray_law hp) (color_meas _),ray_first hp]
  refine ⟨le_trans ?_ hl,hu.trans ?_⟩ <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_right hm ha,mul_le_mul_of_nonneg_right hn ha]

private theorem room (b : Bool) :
    ∃ a : ℝ, 0.51 ≤ a ∧ a ≤ 0.72 ∧ Ioo a (a+0.18) ⊆ pair b := by
  let a : ℝ := if b then 0.72 else 0.51
  have ha : 0.51 ≤ a := by unfold a; split <;> norm_num
  have hb : a ≤ 0.72 := by unfold a; split <;> norm_num
  refine ⟨a,ha,hb,fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := hx
  have hp : 0 < x := by linarith
  have hg : gaussMap x = 1/x-1 := by
    have he : ⌊1/x⌋ = (1:ℤ) := Int.floor_eq_iff.mpr (by
      push_cast
      rw [le_div_iff₀ hp,div_lt_iff₀ hp]
      constructor <;> linarith)
    rw [gaussMap,Int.fract,he,Int.cast_one]
  refine ⟨decide_eq_false (by linarith [threshold.1.2] : ¬x < median),?_⟩
  change bit (gaussMap x) = b
  rw [hg,bit]
  cases b
  · have he : a = 0.51 := rfl
    rw [decide_eq_false_iff_not,sub_lt_iff_lt_add,div_lt_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_right threshold.1.2 hp.le]
  have he : a = 0.72 := rfl
  rw [decide_eq_true_eq,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_right threshold.1.1 hp.le]

theorem pair_share (hp : p ∈ I) (b : Bool) :
    0.11*load (ray p) (prepend true univ) ≤ load (ray p) (prepend true (pair b)) := by
  obtain ⟨a,ha,hb,hs⟩ := room b
  have hh := hp.1
  have ht := mark.1
  rw [transfer (ray_law hp) (pair_meas _),ray_first hp]
  refine le_trans ?_ ((ray_law hp).lift.mono hs)
  refine le_trans ?_ ((ray_law hp).lift.lower (c := 1/(3+p)) measurableSet_Ioo ?_)
  · rw [width (by linarith) (by linarith) (by linarith)]
    field_simp
    linarith
  intro x hx hx'
  have hm : median < x := by linarith [hx'.1,threshold.1.2]
  rw [lift_ray hp hx,show start x = 2+x by norm_num [start,firstYes,hm.not_ge]]
  refine le_trans ?_ (coarse (show 2 ≤ 2+x+p by linarith [hx.1])).1
  exact one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith [hx.2])

theorem Law.union {A B : Set ℝ} (hf : Law f) (hb : MeasurableSet B) (hd : Disjoint A B) :
    load f (A ∪ B) = load f A + load f B :=
  setIntegral_union hd hb hf.int.integrableOn hf.int.integrableOn

theorem two (hf : Law f) (v : ℕ → Bool) (s : ℕ) :
    load f (post v s (color false)) + load f (post v s (color true)) = load f (spell v s) := by
  have hd : Disjoint (post v s (color false)) (post v s (color true)) :=
    disjoint_left.mpr fun _ hx hy => Bool.false_ne_true (hx.2.symm.trans hy.2)
  rw [← hf.union (post_meas _ _ (color_meas _)) hd]
  congr 1
  ext x
  simp only [post,mem_union,mem_inter_iff,mem_preimage,color,mem_ofPred_eq]
  cases bit (gaussMap^[s] x) <;> simp

/-- Bounds uniform over the full history, including mixtures of digit histories. -/
theorem shares (hf : Past f) (hv : v n = true) :
    load f (post v (n+1) (color false)) ∈
      Icc (0.585*load f (spell v (n+1))) (0.665*load f (spell v (n+1))) ∧
    ∀ b, 0.11*load f (spell v (n+1)) ≤ load f (post v (n+1) (pair b)) := by
  have hm := post_meas v (n+1) MeasurableSet.univ
  have ht := post_meas v (n+1) (color_meas true)
  have h₁ := hf.cmp ht hm (by norm_num : (0:ℝ) ≤ 0.415)
    (extend hv (color_meas _) MeasurableSet.univ (by norm_num) (fun _ hp => (first_share hp).2))
  have h₂ := hf.cmp hm ht (by norm_num : (0:ℝ) ≤ 1/0.335)
    (extend hv MeasurableSet.univ (color_meas _) (by norm_num)
      (fun _ hp => by linarith only [(first_share hp).1]))
  rw [post_all] at h₁ h₂
  refine ⟨?_,fun b => ?_⟩
  · constructor <;> linarith only [h₁,h₂,two hf.toLaw v (n+1)]
  have h₃ := hf.cmp hm (post_meas _ _ (pair_meas b)) (by norm_num : (0:ℝ) ≤ 1/0.11)
    (extend hv MeasurableSet.univ (pair_meas b) (by norm_num)
      (fun _ hp => by linarith only [pair_share hp b]))
  rw [post_all] at h₃
  linarith only [h₃]

def value (f : ℝ → ℝ) (v : ℕ → Bool) (s : ℕ) :=
  (load f (spell v s) + load f (post v s (color false)))/3

theorem value_range (hf : Past f) (hv : v n = true) :
    value f v (n+1) ∈ Icc (0.528*load f (spell v (n+1))) (0.555*load f (spell v (n+1))) := by
  have he := (shares hf hv).1
  unfold value
  constructor <;> linarith only [he.1,he.2,hf.nonneg (spell v (n+1))]

end
end Tidal.Balance
