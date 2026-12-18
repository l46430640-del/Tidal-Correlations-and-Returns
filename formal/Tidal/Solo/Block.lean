import Tidal.Scale.Interval
import Tidal.Pattern.Target
import Tidal.Echo.Isolated

open Set Filter Topology Real
namespace Tidal.Solo
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Scale

variable {u v x : ℝ} {i j : ℕ}

/-- Distortion with the sign retained. -/
theorem ratio (x : ℝ) (n : ℕ) (hu : 0 ≤ u) (hv : v ≤ 1) (he : u < v) :
    (-1:ℝ)^n * (branch x n v-branch x n u) ∈
      Icc (len x n/2*(v-u)) (2*len x n*(v-u)) := by
  refine ⟨secant x n hu hv he,?_⟩
  rw [prefix_difference x n hu (hu.trans he.le)]
  have hp := Q_pos x n
  have hl {z : ℝ} (hz : 0 ≤ z) : Q x n ≤ Scale.D x n z :=
    le_add_of_nonneg_right (mul_nonneg (gaussDenoms_bounds ..).2.1 hz)
  have ht := mul_le_mul (hl hu) (hl (hu.trans he.le)) hp.le (D_pos x n hu).le
  apply le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr he.le) (mul_pos hp hp) ht)
  have hh := (div_le_iff₀ (by positivity)).mp (len_bounds x n).1
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr he.le)]

def common (k : ℕ) := [3,1] ++ List.replicate (2*k+16) 3

theorem legal (k : ℕ) : Echo.Legal (common k) := by
  simp [Echo.Legal,common,List.mem_replicate]

theorem count (k : ℕ) : (common k).length = 2*k+18 := by simp [common]

theorem base (p : List ℕ) (hp : Echo.Legal p) :
    ∃ y, ∀ t, gaussWord p t = branch y p.length t := by
  obtain ⟨a,ha⟩ := exists_digitPrefix p hp
  let w : GaussWords p.length := ⟨p,rfl,hp⟩
  have he : gaussCode a ∈ gaussCylinder w.val := by
    change _ ∈ gaussCylinder p
    simpa only [ha] using gaussCode_mem_cylinder a p.length
  refine ⟨gaussCode a,fun t => ?_⟩
  unfold branch
  have hm := (Pattern.code_point a).eq_word (w := w) he
  change _ = gaussWord (word _ _).val t
  rw [hm]

def variant (k d : ℕ) := common k ++ [d,3]

theorem legal_variant (k : ℕ) {d : ℕ} (hd : 1 ≤ d) : Echo.Legal (variant k d) := by
  simp [variant,Echo.Legal]
  rintro i (hi|rfl|rfl)
  · exact legal k i hi
  · exact hd
  decide

theorem far (y : ℝ) (k : ℕ) : len y (common k).length < 1/100000 := by
  have he := decay y 0 18
  rw [show len y 0 = 1 by simp [len,gaussPrefixLength,gaussDenoms],zero_add] at he
  exact (len_mono y (show 18 ≤ (common k).length by rw [count]; omega)).trans_lt
    (by linarith only [he])

theorem step (hz : x ∈ Ioo (0:ℝ) 1) :
    1/20 < gaussWord [3] x - gaussWord [4] x := by
  simp only [gaussWord,gaussInv,Nat.cast_ofNat]
  have hp := hz.1
  have ht := hz.2
  field_simp
  nlinarith

/-- The two choices differ at one count arbitrarily far ahead. Their
separation on the unprefixed interval is bounded below independently of the tail. -/
theorem separation (k : ℕ) :
    ∃ c > 0, ∀ z ∈ Ioo (0:ℝ) 1,
      gaussWord (variant k 3) z - gaussWord (variant k 4) z ∈ Ioo c (1/50000) := by
  obtain ⟨y,he⟩ := base (common k) (legal _)
  have hp := len_pos y (common k).length
  refine ⟨len y (common k).length/40,by positivity,fun z hz => ?_⟩
  let a := gaussWord [3,3] z
  let b := gaussWord [4,3] z
  have ha : a ∈ Ioo (0:ℝ) 1 := gaussWord_mem_open_unit _ (by simp) hz
  have hb : b ∈ Ioo (0:ℝ) 1 := gaussWord_mem_open_unit _ (by simp) hz
  have hd : 1/20 < a-b := step (gaussWord_mem_open_unit [3] (by simp) hz)
  have hm := ratio y (common k).length hb.1.le ha.2.le (by linarith : b < a)
  have hj : Even (common k).length := ⟨k+9,by rw [count]; omega⟩
  rw [hj.neg_one_pow,one_mul,← he,← he] at hm
  rw [variant,variant,gaussWord_append,gaussWord_append]
  refine ⟨lt_of_lt_of_le ?_ hm.1,lt_of_le_of_lt hm.2 ?_⟩
  · linarith only [mul_lt_mul_of_pos_left hd hp]
  linarith only [far y k,mul_lt_mul_of_pos_left (show a-b < 1 by linarith [ha.2,hb.1]) hp]

end
end Tidal.Solo
