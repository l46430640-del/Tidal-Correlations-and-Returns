import Tidal.Scale.Early

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y t u v ε : ℝ} {n : ℕ}

theorem continuant_four (hx : Point x) (ht : t ∈ Ioo (0:ℝ) 1)
    (he : gaussMap^[n] x = gaussWord [1,1,1,1] t) :
    digit x n = 1 ∧ Q x (n+4) = 5*Q x n + 3*(gaussDenoms (digits x) n).2 := by
  obtain ⟨h₁,hh⟩ := head (gaussWord_mem_open_unit [1,1,1] (by simp) ht) (le_refl 1) he
  obtain ⟨h₂,hh⟩ := head (gaussWord_mem_open_unit [1,1] (by simp) ht) (le_refl 1) hh
  obtain ⟨h₃,hh⟩ := head (gaussWord_mem_open_unit [1] (by simp) ht) (le_refl 1) hh
  obtain ⟨h₄,_⟩ := head ht (le_refl 1) hh
  refine ⟨h₁,?_⟩
  simp only [Q,gaussDenoms,hx.nat_digit,h₁,h₂,h₃,h₄,Nat.cast_one]
  ring

theorem tiny {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    gaussWord [100] z ∈ Ioo (0:ℝ) (1/100) := by
  refine ⟨(gaussWord_mem_open_unit _ (by simp) hz).1,?_⟩
  simp only [gaussWord,gaussInv,Nat.cast_ofNat]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [hz.1])

theorem four_bounds (ht : t ∈ Ioo (0:ℝ) (1/100)) :
    gaussWord [1,1,1,1] t ∈ Icc (3/5:ℝ) (601/1000) := by
  have hp := ht.1
  have he : gaussWord [1,1,1,1] t = (3+2*t)/(5+3*t) := by
    simp only [gaussWord,gaussInv,Nat.cast_one]
    field_simp
    ring
  rw [he,mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [ht.2]

theorem two_bounds (ht : t ∈ Ioo (0:ℝ) (1/100)) :
    gaussWord [2] t ∈ Icc (496/1000:ℝ) (1/2) := by
  have hp := ht.1
  simp only [gaussWord,gaussInv,Nat.cast_ofNat]
  rw [mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [ht.2]

theorem below_four (hx : Point x) (ht : t ∈ Ioo (0:ℝ) (1/100))
    (he : gaussMap^[n] x = gaussWord [1,1,1,1] t)
    (hv : v ∈ Icc (496/1000:ℝ) (1/2)) (hy : y = branch x n v)
    (hg : 93/32*ε ≤ |x-y|) :
    digit x n = 1 ∧ ε * Q x (n+4)^2 < 1 := by
  obtain ⟨h₁,hq⟩ := continuant_four hx ⟨ht.1,by linarith [ht.2]⟩ he
  have hu := four_bounds ht
  let u := gaussWord [1,1,1,1] t
  have hu' : u ∈ Icc (3/5:ℝ) (601/1000) := hu
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have hs : |u-v| ≤ 21/200 := by
    rw [abs_le]
    constructor <;> linarith only [hv.1,hv.2,hu'.1,hu'.2]
  have hp' := (gaussDenoms_bounds (digits x) n).2.1
  have hu₁ : Q x (n+4) ≤ 5 * D x n u := by
    rw [hq,D,gaussDenom]
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hu'.1 hp']
  have hv₁ : Q x (n+4) ≤ 11/2 * D x n v := by
    rw [hq,D,gaussDenom]
    unfold Q
    linarith only [mul_le_mul_of_nonneg_left hv.1 hp',(gaussDenoms_bounds (digits x) n).2.2,hp']
  have hb := mul_le_mul hu₁ hv₁ (Q_pos ..).le ((Q_pos ..).le.trans hu₁)
  have hm := mul_le_mul hg hb (mul_self_nonneg _) (abs_nonneg _)
  have hd : |x-y| * (D x n u*D x n v) ≤ 21/200 :=
    (distance hx he hv' hy).trans_le hs
  exact ⟨h₁,by linarith only [hm,hd]⟩

theorem slow {A σ l δ : ℝ} {E H : Set ℝ} {f : ℝ → ℝ}
    (h : Supply A σ l E H f) (hA : error A ≤ 1/32) (hh : Streak.side σ n = -1)
    (hx : gaussMap^[n] (f l) ∈ gaussCylinder [1,1,1,1,100])
    (hr : Available f l σ δ H n {[2,100]}) :
    ∃ ε ∈ H, ε ∈ Ioo 0 δ ∧ Ring (digit (f l)) (digit (f (l+ε))) ε n 5 := by
  obtain ⟨z,hz,hz'⟩ := hx
  obtain ⟨w,hw,hi⟩ := hr
  have hu : gaussMap^[n] (f l) = gaussWord [1,1,1,1] (gaussWord [100] z) := hz'.symm
  have hv := two_bounds (tiny hw)
  let v := gaussWord [2,100] w
  have hv' : v ∈ Icc (496/1000:ℝ) (1/2) := hv
  have ht := gaussWord_mem_open_unit [2,100] (by simp) hw
  have hd : 0 < Streak.side σ n * (v-gaussMap^[n] (f l)) := by
    rw [hh,hu]
    linarith only [hv'.2,(four_bounds (tiny hz)).1]
  obtain ⟨ε,hε,he,hy⟩ := hi [2,100] (by simp) hd
  have hs := supply_gap h hε he.1
  obtain ⟨h₁,h₂⟩ := below_four h.point (tiny hz) hu hv' hy (strong_gap h hε he.1 hA)
  obtain ⟨ha,hv⟩ := common_prefix hs.right ht hy
  have h₃ := (head (gaussWord_mem_open_unit [100] (by simp) hw) (by decide : 1 ≤ 2) hv).1
  have hn := split_eq h.point hs.right ha (by omega)
  refine ⟨ε,hε,he,hn,show alarm (f l) ε = n+5 from ?_⟩
  have hm := hs.locate.2
  rw [hn] at hm
  have hk : ¬ alarm (f l) ε ≤ n+4 := fun hl => h₂.not_ge
    ((Streak.alarm_first _ he.1).1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Q_pos ..).le (Q_mono _ hl) _) he.1.le))
  omega

end
end Tidal.Scale
