import Tidal.Rival.Jump
import Tidal.Streak.Cross

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Letter (bits)

variable {x y r σ : ℝ} {i : ℕ}

def History (x y : ℝ) (i : ℕ) :=
  Agree i x y ∧ ∀ j ≤ i, bits x j = bits y j

theorem History.of_last (hx : Base x) (hy : Base y) (ha : Agree i x y)
    (he : bits x i = bits y i) : History x y i := by
  refine ⟨ha,fun j hj => ?_⟩
  by_contra hd
  exact (Streak.run hx hy ha hd).1 i ⟨hj,le_rfl⟩ he

theorem History.trans {z : ℝ} (h : History x y i) (h' : History y z i) : History x z i :=
  ⟨fun j hj => (h.1 j hj).trans (h'.1 j hj),fun j hj => (h.2 j hj).trans (h'.2 j hj)⟩

theorem origin (hx : Base x) (hy : Base y) (ha : Agree (i+1) x y)
    (hj : 16 ≤ jump x i) : History x y i := by
  have ht : ∀ u : ℝ, 16 ≤ jump u i → Point u → bits u i = true := by
    intro u h hu
    have hv : gaussMap^[i] u < 2/5 := by
      by_contra! ht
      linarith only [(scaled hu i).2,mul_le_mul h ht (by norm_num) (by linarith)]
    exact decide_eq_true (hv.trans Streak.center.1)
  exact History.of_last hx hy (ha.mono i.le_succ)
    ((ht x hj hx.typical.1).trans (ht y ((same ha).2 ▸ hj) hy.typical.1).symm)

def Edge (σ r : ℝ) (i : ℕ) (u : ℝ) :=
  (Streak.side σ i = 1 ∧ u < r/16) ∨ (Streak.side σ i = -1 ∧ 1-r/16 < u)

private theorem cross (hx : Point x) (hy : Point y) (ha : Agree i x y)
    (hr : r ∈ Ioo (0:ℝ) (1/4096))
    (hs : Streak.Sign σ) (he : 0 < σ*(y-x)) (hu : Edge σ r i (gaussMap^[i+1] x))
    (hd : r/8 ≤ |1/gaussMap^[i] x-1/gaussMap^[i] y|)
    (hb : |1/gaussMap^[i] x-1/gaussMap^[i] y| < 1/8) :
    digit x i ≠ digit y i ∧ differs x y (i+1) := by
  have hm := Streak.monotone hx hy ha hs he
  have hx' := (hx.iter (i+1)).1
  have hy' := (hy.iter (i+1)).1
  rcases hu with ⟨hs',hu⟩|⟨hs',hu⟩
  · rw [hs',one_mul,sub_pos] at hm
    have ht := one_div_lt_one_div_of_lt (hx.iter i).1.1 hm
    rw [abs_of_pos (sub_pos.mpr ht),hx.reciprocal,hy.reciprocal] at hd hb
    have hh : (digit y i : ℝ) < digit x i := by linarith only [hd,hy'.1,hu,hr.1]
    have hh' : digit y i < digit x i := by exact_mod_cast hh
    have hp : (digit y i : ℝ)+1 ≤ digit x i := by exact_mod_cast hh'
    have h₁ : gaussMap^[i+1] x < median := by linarith [Streak.center.1,hr.2]
    have h₂ : ¬ gaussMap^[i+1] y < median := by linarith [Streak.center.2,hx'.1]
    exact ⟨hh'.ne',by unfold differs bit; rw [decide_eq_true h₁,decide_eq_false h₂]; decide⟩
  rw [hs',neg_one_mul,neg_sub,sub_pos] at hm
  have ht := one_div_lt_one_div_of_lt (hy.iter i).1.1 hm
  rw [abs_of_neg (sub_neg.mpr ht),hx.reciprocal,hy.reciprocal] at hd hb
  have hh : (digit x i : ℝ) < digit y i := by linarith only [hd,hy'.2,hu,hr.1]
  have hh' : digit x i < digit y i := by exact_mod_cast hh
  have hp : (digit x i : ℝ)+1 ≤ digit y i := by exact_mod_cast hh'
  have h₁ : ¬ gaussMap^[i+1] x < median := by linarith [Streak.center.2,hr.2]
  have h₂ : gaussMap^[i+1] y < median := by linarith [Streak.center.1,hx'.2]
  exact ⟨hh'.ne,by unfold differs bit; rw [decide_eq_false h₁,decide_eq_true h₂]; decide⟩

/-- The first different length is completed at the first different bit. -/
theorem early (hx : Base x) (hy : Base y) (hj : 16 ≤ jump x i)
    (hr : r ∈ Ioo (0:ℝ) (1/4096)) (hs : Streak.Sign σ)
    (he : 0 < σ*(y-x)) (hu : Edge σ r i (gaussMap^[i+1] x))
    (h₁ : 3/4*r*width x i ≤ |x-y|) (h₂ : |x-y| ≤ 6*r*width x i) :
    History x y i ∧ Echo.splitAt x y = i ∧ gap x y = i+1 := by
  obtain ⟨ha,hx',hy',hd,hb⟩ := movement hx.typical.1 hy.typical.1 hj hr h₁ h₂
  have h := History.of_last hx hy ha (hx'.trans hy'.symm)
  obtain ⟨hn,hg⟩ := cross hx.typical.1 hy.typical.1 ha hr hs he hu hd hb
  exact ⟨h,Scale.split_eq hx.typical.1 hy.typical.1 ha hn,
    first_eq (P := differs x y) ⟨hg,fun _ hk => not_not.mpr (h.2 _ (Nat.le_of_lt_succ hk))⟩⟩

end
end Tidal.Rival
