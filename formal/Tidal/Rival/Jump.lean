import Tidal.Scale.Branch
import Tidal.Alert.Window

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy Deviation Crossover

def width (x : ℝ) (i : ℕ) := 1/Q x (i+1)^2
def jump (x : ℝ) (i : ℕ) := Q x (i+1)/Q x i

variable {x y r : ℝ} {i : ℕ}

theorem width_pos (x : ℝ) (i : ℕ) : 0 < width x i := by
  have := Q_pos x (i+1)
  unfold width
  positivity

theorem comparable (x : ℝ) (i : ℕ) :
    width x i ≤ 2*len x (i+1) ∧ len x (i+1) ≤ width x i := by
  obtain ⟨h₁,h₂⟩ := len_bounds x (i+1)
  rw [mul_comm,← div_div] at h₁
  exact ⟨by unfold width; linarith,h₂⟩

theorem same (ha : Agree (i+1) x y) :
    width x i = width y i ∧ jump x i = jump y i := by
  unfold width jump
  rw [same_Q ha,same_Q (ha.mono i.le_succ)]
  exact ⟨rfl,rfl⟩

theorem scaled (hx : Point x) (i : ℕ) :
    jump x i * gaussMap^[i] x ∈ Icc (1/2:ℝ) 2 := by
  have hb (j : ℕ) : Q x j ≤ Scale.D x j (gaussMap^[j] x) ∧
      Scale.D x j (gaussMap^[j] x) ≤ 2*Q x j :=
    ⟨le_add_of_nonneg_right (mul_nonneg (gaussDenoms_bounds ..).2.1 (hx.iter j).1.1.le),
      (Scale.D_le _ _ (hx.iter j).1.2.le).trans (Scale.denom_one _ _).2.2⟩
  have h := Scale.advance hx i
  have hu := (hx.iter i).1.1
  rw [jump,div_mul_eq_mul_div]
  exact ⟨(le_div_iff₀ (Q_pos _ _)).mpr (by linarith only [h,(hb i).1,mul_le_mul_of_nonneg_right (hb (i+1)).2 hu.le]),
    (div_le_iff₀ (Q_pos _ _)).mpr (by linarith only [h,(hb i).2,mul_le_mul_of_nonneg_right (hb (i+1)).1 hu.le])⟩

/-- A step smaller than r times the new cylinder scale stays in
the old cylinder and moves the reciprocal by order r. -/
theorem movement (hx : Point x) (hy : Point y) (hj : 16 ≤ jump x i)
    (hr : r ∈ Ioo (0:ℝ) (1/4096))
    (h₁ : 3/4*r*width x i ≤ |x-y|) (h₂ : |x-y| ≤ 6*r*width x i) :
    let u := gaussMap^[i] x
    let v := gaussMap^[i] y
    Agree i x y ∧ bit u = true ∧ bit v = true ∧
    r/8 ≤ |1/u-1/v| ∧ |1/u-1/v| < 1/8 := by
  intro u v
  let J := jump x i
  have hJ : 16 ≤ J := hj
  have hp : 0 < J := by linarith
  have hq := Q_pos x i
  have hw := width_pos x i
  have he : J^2 * exp (Watch.time x i) * width x i = 1 := by
    rw [Watch.time,two_mul,exp_add,exp_log hq,width]
    have ht := Q_pos x (i+1)
    unfold J jump
    field_simp
  have hx' : 1/2 ≤ J*u ∧ J*u ≤ 2 := scaled hx i
  have hu : u < 2/5 := by
    by_contra! hh
    linarith only [hx'.2,mul_le_mul hJ hh (by norm_num) hp.le]
  have ha : Agree i x y := by
    have hlo : 1/(4*J) ≤ u := (div_le_iff₀ (by positivity)).mpr (by linarith only [hx'.1])
    have hhi : u ≤ 1-1/(4*J) := by linarith
    have hb : 6*r*width x i < len x i/2*(1/(4*J)) := by
      have ht := (len_bounds x i).1
      have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht two_pos.le)
        (show 0 ≤ 1/(4*J) by positivity)
      apply lt_of_lt_of_le _ h₃
      rw [show 1/(2*Q x i^2)/2*(1/(4*J)) = J*width x i/16 by
        unfold J jump width
        have := Q_pos x (i+1)
        field_simp
        norm_num]
      rw [← div_mul_eq_mul_div]
      exact mul_lt_mul_of_pos_right (by linarith [hr.2]) hw
    obtain ⟨v,hv,hv'⟩ := local_inverse hx (by positivity) hlo hhi (h₂.trans_lt hb)
    exact (Scale.common_prefix hy
      (show v ∈ Ioo (0:ℝ) 1 by constructor <;> linarith [hv.1,hv.2]) hv'.symm).1
  have ht := Watch.expansion_bounds hx hy ha
  have h₃ : 3/4*r ≤ J^2 * |u-v| := by
    have h₄ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ht.1) (sq_nonneg J)
    linarith only [h₄,congrArg (fun z => 3/4*r*z) he]
  have h₄ : J^2 * |u-v| ≤ 24*r := by
    have h₅ := mul_le_mul_of_nonneg_left (ht.2.trans (mul_le_mul_of_nonneg_left h₂
      (by positivity))) (sq_nonneg J)
    linarith only [h₅,congrArg (fun z => 24*r*z) he]
  have hd : J*|u-v| < 1/4 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [hr.2,h₄,hJ]
  rw [← abs_of_pos hp,← abs_mul,abs_lt] at hd
  have hv' : 1/4 ≤ J*v ∧ J*v ≤ 3 :=
    ⟨by linarith only [hd.2,hx'.1],by linarith only [hd.1,hx'.2]⟩
  have hv : v < 2/5 := by
    by_contra! hh
    linarith only [hv'.2,mul_le_mul hJ hh (by norm_num) hp.le]
  refine ⟨ha,decide_eq_true (hu.trans Streak.center.1),
    decide_eq_true (hv.trans Streak.center.1),?_⟩
  have u₀ : 0 < u := (hx.iter i).1.1
  have v₀ : 0 < v := (hy.iter i).1.1
  have hi : |1/u-1/v| * (J*u*(J*v)) = J^2*|u-v| := by
    rw [show 1/u-1/v = (v-u)/(u*v) by field_simp,abs_div,abs_sub_comm v,
      abs_of_pos (mul_pos u₀ v₀)]
    field_simp
  have hlo : 1/8 ≤ J*u*(J*v) := by
    linarith only [mul_le_mul hx'.1 hv'.1 (by norm_num) (by positivity)]
  have hhi : J*u*(J*v) ≤ 6 := by
    linarith only [mul_le_mul hx'.2 hv'.2 (by positivity) (by norm_num)]
  exact ⟨by linarith only [hi,h₃,mul_le_mul_of_nonneg_left hhi (abs_nonneg (1/u-1/v))],
    by linarith only [hr.2,hi,h₄,mul_le_mul_of_nonneg_left hlo (abs_nonneg (1/u-1/v))]⟩

end
end Tidal.Rival
