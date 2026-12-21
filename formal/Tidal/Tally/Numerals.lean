import Tidal.Tally.Rates

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Timing Shadow
open scoped Classical
variable {C x K M t θ z : ℝ} {J : ℕ → ℕ} {i k : ℕ}

open BianchiIX Entropy Crossover Watch
variable {S : Set ℝ} {ε D y : ℝ} {n : ℕ}

/-- Only the counts between consecutive marks enter the recursion. -/
def pair (D : ℕ → ℕ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | k+1 => (D k*(pair D k).1+(pair D k).2,(pair D k).1)

def clock (D : ℕ → ℕ) (k : ℕ) := 2*log (pair D k).1

theorem denoms (hx : Point x) (k : ℕ) :
    pair (digit x) k = gaussDenoms (digits x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pair,ih,gaussDenoms,hx.nat_digit]

theorem offset (hx : Point x) (a n : ℕ) :
    clock (fun i => digit x (a+i)) n = time (gaussMap^[a] x) n := by
  have he : (fun i => digit x (a+i)) = digit (gaussMap^[a] x) := by
    ext i
    rw [digit,digit,add_comm,Function.iterate_add_apply]
  rw [he,clock,denoms (hx.iter a)]
  rfl

theorem interval (hx : Point x) (a n : ℕ) :
    |time x (a+n)-time x a-clock (fun i => digit x (a+i)) n| ≤ 4*log 2 := by
  rw [offset hx,abs_le]
  have hd : sum x (a+n) = sum x a + sum (gaussMap^[a] x) n := birkhoffSum_add ..
  unfold time
  constructor <;> linarith only [hd,(hx.logQ (a+n)).1,(hx.logQ (a+n)).2,
    (hx.logQ a).1,(hx.logQ a).2,((hx.iter a).logQ n).1,((hx.iter a).logQ n).2,log_two_pos]

theorem recenter (hM : Calm M x) (hx : Point x) (k : ℕ) :
    let D := fun i => digit x (k+i)
    ∀ a n : ℕ, 0 ≤ clock D (a+n)-clock D a ∧
      clock D (a+n)-clock D a ≤ M*(n+log (size (k+a)))+8*log 2 := by
  intro D a n
  refine ⟨sub_nonneg.mpr ?_,?_⟩
  · dsimp only [D]
    rw [offset hx,offset hx]
    exact monotone _ (Nat.le_add_right ..)
  have h₁ := (abs_le.mp (interval hx k (a+n))).1
  have h₂ := (abs_le.mp (interval hx k a)).2
  have h₃ := hM (k+a) n
  rw [← add_assoc] at h₁
  unfold time at h₁ h₂
  dsimp only [D]
  linarith only [h₁,h₂,h₃]

end
end Tidal.Tally
