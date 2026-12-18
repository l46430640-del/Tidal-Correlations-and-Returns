import Tidal.Scale.Value
import Tidal.Streak.Burst

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {x y A σ ε l m : ℝ} {E : Set ℝ} {f : ℝ → ℝ}

def denominator (r : ℕ → ℕ) (n : ℕ) :=
  (gaussDenoms (fun i => ⟨max 1 (r i),by omega⟩) n).1

theorem recorded {A C : ℝ} (b : Letter.Logbook A C x) (hx : Point x) (i : ℕ) :
    denominator b.length i = (b.continuants i).1 := by
  rw [b.digits,b.Q_eq hx]
  rfl

def clock (r : ℕ → ℕ) (ε : ℝ) := Streak.trigger (denominator r) ε

structure Order (A ε : ℝ) (r s : ℕ → ℕ) : Prop where
  first : First (fun i => r i ≠ s i) (Echo.firstLength r s)
  alarm : First (fun i => 1 ≤ ε*denominator r i^2) (clock r ε)
  bounds : let n := Echo.firstLength r s
           ε * denominator r n^2 ≤ 2/3 ∧ 1/8 ≤ ε * denominator r (n+3)^2
  after : clock r ε ∈ Icc (Echo.firstLength r s+1) (Echo.firstLength r s+5)
  recover : ∀ k : ℕ, abs (value r s (Echo.firstLength r s+3+k) - ε) ≤ tolerance A k * ε

theorem Calibrated.order (h : Calibrated A σ E f) (hl : l ∈ E) (hm : m ∈ E) (he : l ≠ m) :
    Order A |m-l| (digit (f l)) (digit (f m)) := by
  have hs := h.separation hl hm he
  obtain ⟨ha,h₁⟩ := hs.near.spec
  obtain ⟨hlow,_,high⟩ := hs.shell ha h₁.1
  exact ⟨h₁,Streak.alarm_first _ hs.positive,⟨hlow,high⟩,hs.locate,h.recover hl hm h₁.1⟩

end
end Tidal.Scale
