import Tidal.Spelling.Ratios
import Tidal.Spelling.Portion

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Fresh (spell)
open Subsequence (letter)

variable {x y z v P σ : ℝ} {n k d : ℕ} {b : Bool}

private theorem tall {a c v D : ℝ} (ha : 10000 ≤ a) (hv : 0 < v)
    (hh : v ≤ a+1) (hd : D ∈ Icc (2/5:ℝ) 1) (he : D ≤ |v-c|) :
    v*c ≤ 1001/1000/D * |v-c| * a^2 := by
  have hp : 0 < D := lt_of_lt_of_le (by norm_num) hd.1
  have h₁ : D*c ≤ |v-c| * (v+1) := by
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (v-c)) hp.le,
      mul_le_mul_of_nonneg_left he hv.le,mul_le_mul_of_nonneg_right hd.2 (abs_nonneg (v-c))]
  have h₂ : v*(v+1) ≤ 1001/1000*a^2 := by
    refine (mul_le_mul hh (show v+1 ≤ a+2 by linarith) (by linarith) (by linarith)).trans ?_
    nlinarith only [ha,sq_nonneg (a-10000)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left h₁ hv.le,
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg (v-c))]

theorem Prior.tall (h : Prior σ n v z) (hb : letter v (n+1) = b)
    (hp : 0 ≤ P) (hy : Point y) (hs : digit v n = digit y n) (hd : 10000 ≤ digit y n) :
    (recip v n+P)*(recip z n+P) ≤ 1001/1000/room (toward σ n) b (gaussMap^[n+1] v) *
      |recip v n-recip z n| * (recip y n+P)^2 := by
  have hr := room_range (toward σ n) (h.point.iter (n+1)).1 hb
  have hv : 0 < recip v n := one_div_pos.mpr (h.point.iter n).1.1
  rw [← add_sub_add_right_eq_sub (recip v n) (recip z n) P]
  refine Spelling.tall ?_ (by positivity) ?_ hr ?_
  · have hh : (10000:ℝ) ≤ digit y n := by exact_mod_cast hd
    rw [recip,hy.reciprocal]
    linarith only [hh,hp,(hy.iter (n+1)).1.1]
  · rw [recip,recip,hy.reciprocal,h.point.reciprocal,hs]
    linarith only [(hy.iter (n+1)).1.1,(h.point.iter (n+1)).1.2]
  rw [add_sub_add_right_eq_sub]
  exact (h.distance hb).1

variable {S : Set ℝ} {u : ℕ → Bool}

/-- One fixed digit. The same bound covers large digits and
bounded ones with an extra matched one in the suffix. -/
theorem allowance (σ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hk : 0 < k) (hp : 0 ≤ P) (h : S.Nonempty)
    (hy : ∀ y ∈ S, Point y) (hd : ∀ y ∈ S, digit y n = d)
    (hs : Portion r u k (gaussMap^[n+1] '' S))
    (ha : 10000 ≤ d ∨ Portion r u (k+1) (gaussMap^[n+1] '' S)) :
    ∃ p > (0:ℝ), ∃ m ≥ (0:ℝ), p*m ≤ 1.199 ∧
      phase (gaussMap^[n+1] '' S) ≤ ENNReal.ofReal (m*(r*peak k)) ∧
      ∀ y ∈ S, ∃ v ∈ S, ∀ z, Prior σ n v z →
        (recip v n+P)*(recip z n+P) ≤ p*|recip v n-recip z n| * (recip y n+P)^2 := by
  have hb (y) (hh : y ∈ S) : letter y (n+1) = u 0 :=
    (head_tail hk (hs.letters (mem_image_of_mem _ hh))).1
  rcases ha with ha|ha
  · obtain ⟨_,⟨v,hv,rfl⟩,ht⟩ := hs.room_for (h.image _) (toward σ n)
    let D := room (toward σ n) (u 0) (gaussMap^[n+1] v)
    have ht' : 0 < D := lt_of_lt_of_le (by norm_num)
      (room_range (toward σ n) ((hy v hv).iter (n+1)).1 (hb v hv)).1
    refine ⟨1001/1000/D,by positivity,1.197*D,by positivity,?_,ht,fun y h₁ =>
      ⟨v,hv,fun z hz => hz.tall (hb v hv) hp (hy y h₁) ((hd _ hv).trans (hd _ h₁).symm)
        (by rw [hd y h₁]; exact ha)⟩⟩
    field_simp
    linarith
  have hall (y) (h₁ : y ∈ S) := fun z (hz : Prior σ n y z) => hz.bounded (hb y h₁) hp
  have ht : peak (k+1) ≤ 4143/10000*peak k :=
    (next_peak k).1.trans (mul_le_mul_of_nonneg_right threshold.1.2 (peak_pos k).le)
  cases he : u 0 with
  | true =>
    refine ⟨11/4,by norm_num,4143/10000,by norm_num,by norm_num,
      ha.amount.trans (ENNReal.ofReal_le_ofReal (by
        linarith only [mul_le_mul_of_nonneg_left ht hr])),
      fun y hh => ⟨y,hh,?_⟩⟩
    simpa only [he,if_true] using hall y hh
  | false =>
    refine ⟨3,by norm_num,947/1000*(4143/10000),by norm_num,by norm_num,
      (ha.zero he).trans (ENNReal.ofReal_le_ofReal (by
        linarith only [mul_le_mul_of_nonneg_left ht hr])),
      fun y hh => ⟨y,hh,?_⟩⟩
    simpa only [he,Bool.false_eq_true,if_false] using hall y hh

end
end Tidal.Spelling
