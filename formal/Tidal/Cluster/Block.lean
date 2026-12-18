import Tidal.Cluster.Room
import Tidal.Watch.Readout

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

/-- Free choices of large digits are reserved for ones.
At zeros a single digit suffices. -/
def allowed (b : Bool) (j : ℕ) := if b then 400000000 ≤ j else j = 1

def bright (_i : ℕ) := true

structure Block (u : ℕ → Bool) (x : ℝ) (n p : ℕ) : Prop where
  le : n ≤ p
  word : ∀ i ∈ Ico n p, allowed (u (i-n)) (digit x i)

structure Hit (u : ℕ → Bool) (A T : ℝ) (L n p : ℕ) (x : ℝ) : Prop extends Block u x n p where
  nonempty : n < p
  penult : Q x (p-1)^2 ≤ T*Q x n^2
  speed : T*Q x n ≤ Q x p
  clear : x ∉ risk A (64*radius x n T) n L

variable {u : ℕ → Bool} {x y A T P : ℝ} {a n p L : ℕ}

theorem Block.high (h : Block u x n p) (hi : a ∈ Ico n p) (hu : u (a-n) = true) :
    400000000 ≤ digit x a := by
  have he := h.word a hi
  rwa [allowed,hu,if_pos rfl] at he

theorem Block.large (h : Block u x n p) (hi : a ∈ Ico n p) (hu : u (a-n) = true) :
    5 ≤ digit x a :=
  le_trans (by decide) (h.high hi hu)

theorem Block.ones (h : Block bright x n p) (i : ℕ) (hi : i ∈ Ico n p) : 5 ≤ digit x i :=
  h.large hi rfl

theorem agree {z : ℝ} (h : Agree p x y) (h' : Agree p y z) : Agree p x z :=
  fun i hi => (h i hi).trans (h' i hi)

theorem label (hx : Point x) (hy : Point y) (ha : Agree p x y) (hi : a < p) :
    digit x a = digit y a := by rw [← hx.nat_digit,← hy.nat_digit,ha a hi]

theorem advance (hx : Point x) (p : ℕ) :
    digit x p*Q x p ≤ Q x (p+1) ∧ Q x (p+1) ≤ ((digit x p:ℝ)+1)*Q x p := by
  rw [← hx.nat_digit]
  exact ⟨le_add_of_nonneg_right (gaussDenoms_bounds ..).2.1,(Q_step ..).2⟩

theorem Block.copy (h : Block u x n p) (hx : Point x) (hy : Point y) (ha : Agree p x y) :
    Block u y n p :=
  ⟨h.le,fun i hi => (label hx hy ha hi.2) ▸ h.word i hi⟩

theorem Block.extend (h : Block u x n p) (hx : Point x) (hy : Point y) (ha : Agree p x y)
    (hd : allowed (u (p-n)) (digit y p)) : Block u y n (p+1) := by
  have h' := h.copy hx hy ha
  refine ⟨Nat.le_succ_of_le h'.le,?_⟩
  rintro i ⟨hi,hj⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh|rfl
  · exact h'.word i ⟨hi,hh⟩
  exact hd

theorem close (hx : Point x) (hy : Point y) (he : Agree p x y)
    (ht : 0 < T) (hs : T*Q x n ≤ Q x p) :
    |x-y| ≤ radius x n T := by
  refine (Watch.diameter hx hy he).trans ((len_bounds ..).2.trans ?_)
  rw [radius,mesh,div_div,mul_comm _ (T^2),← mul_pow]
  exact one_div_le_one_div_of_le (pow_pos (mul_pos ht (Q_pos ..)) _) (pow_le_pow_left₀ (mul_pos ht (Q_pos ..)).le hs _)

/-- Discard twice the required margin. Every point in the same final
cylinder then avoids all the specified boundaries. -/
theorem Block.hits (h : Block u x n p) (hx : Point x) (hy : Point y) (he : Agree p x y)
    (hp : n < p) (ht : 0 < T) (hs : T*Q x n ≤ Q x p)
    (hb : Q x (p-1)^2 ≤ T*Q x n^2) (hc : x ∉ risk A (128*radius x n T) n L) :
    Hit u A T L n p y := by
  have hn := he.mono h.le
  refine ⟨h.copy hx hy he,hp,?_,by rwa [← same_Q hn,← same_Q he],?_⟩
  · rwa [← same_Q hn,← same_Q (he.mono (Nat.sub_le p 1))]
  rintro ⟨a,ha,hl,j,hj⟩
  have hv := hn.mono ha
  apply hc
  refine ⟨a,ha,hl,j,?_⟩
  have hh := (gain hx hy hv).2.trans
    (mul_le_mul_of_nonneg_left (close hx hy he ht hs) (by positivity))
  rw [radius,mesh,← same_Q hn,← same_Q hv] at hj
  refine (abs_sub_le _ (gaussMap^[a] y) _).trans ?_
  change |gaussMap^[a] y-j/A| ≤ 64*radius x n T*Q x a^2 at hj
  linarith only [hh,hj,mul_nonneg (radius_pos x n ht).le (sq_nonneg (Q x a))]

end
end Tidal.Cluster
