import Tidal.Assembly.Equivalent
import Tidal.Assembly.Guessing

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Spelling (peak peak_pos)

variable {δ d C σ c r α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {w W R k q : ℕ}

/-- One further match more than compensates for the gap between
the two error estimates. This is strict even for the empty word. -/
theorem one_more (k : ℕ) : 6/5*peak (k+1) < 249/500*peak k := by
  linarith only [(Spelling.next_peak k).1,peak_pos k,
    mul_le_mul_of_nonneg_right Spelling.threshold.1.2 (peak_pos k).le]

/-- At the new price and lead, the current pair alone suffices with
strictly lower error, even if the reader must answer on the due round.
The last bit prediction reduces the error bound by a third; the
original certificate still works for all noise and rounding choices. -/
def Improves (N : Assembly δ d C σ u S) (W : ℕ) (r α : ℝ) :=
  ∃ β ∈ Ioo (0:ℝ) α, (∀ R : ℕ, 1 < R → r ∈ N.independent R W β) ∧
    (∀ R : ℕ, 1 < R → r ∈ N.independent R W (2/3*β)) ∧
    ∀ B η J, N.Offers B η J → ∀ b : ℝ, ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S,
      ∀ γ > β, ∀ᶠ t in 𝓝[>] (0:ℝ), volume (Ioo 0 t ∩
        {ε | N.Supplied B η J W (Bell.price r b) ⟨l,hl⟩ ε}ᶜ) ≤ ENNReal.ofReal (γ*t)

theorem Aligned.improves (h : N.Aligned v) (hu : N.Autonomous) (hg : N.Guessing)
    (hk : 0 < k) (ha : 6/5*peak k < α) (hc : 2*((W:ℝ)+k) < r) : N.Improves W r α :=
  ⟨_,⟨mul_pos (by norm_num) (peak_pos k),ha⟩,fun _ hR => h.independent hu hR hk le_rfl hc,
    fun _ hR => h.guess hg hR hk (by linarith) hc,fun _ _ _ ho => ho W k hk r hc⟩

/-- Giving up q rounds, or raising the log log coefficient by 2q,
suffices to dispense with both the amplitude and all old displays. -/
def Allowance (N : Assembly δ d C σ u S) (q : ℕ) (α : ℝ) :=
  ∀ R : ℕ, 1 < R → ∀ w : ℕ, ∀ c ∈ N.feasible R w α,
    ∀ W : ℕ, ∀ r : ℝ, c-2*w+2*q ≤ r-2*W → N.Improves W r α

theorem Aligned.allowance (h : N.Aligned v) (hu : N.Autonomous) (hg : N.Guessing)
    (hl : N.Obstruction) (hd : N.ExactLoss) (hp : 0 < volume S)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) : N.Allowance 1 α := by
  obtain ⟨j,hj,hi⟩ := crossing ha
  intro R hR w c hc W r hr
  have hc' : 2*((w:ℝ)+j) < c := by
    cases j with
    | zero =>
      rw [Nat.cast_zero]
      linarith only [h.strict hl hp hR ha hc]
    | succ i =>
      rw [Nat.cast_succ,← add_assoc]
      exact h.surcharge hd hp hR ⟨ha.1,hi i (Nat.lt_succ_self i)⟩ hc
  apply h.improves hu hg (by omega) ((one_more j).trans_le hj)
  push_cast at hr ⊢
  linarith only [hr,hc']

theorem Aligned.percent_allowance (h : N.Aligned v) (hu : N.Autonomous) (hg : N.Guessing)
    (hd : N.ExactLoss) (hp : 0 < volume S) : N.Allowance 1 (1/100) := by
  intro R hR w c hc W r hr
  have hx := h.surcharge hd hp hR (s := 4) ⟨by norm_num,fourth⟩ hc
  apply h.improves hu hg (by norm_num) sixth
  push_cast at hr hx ⊢
  linarith only [hr,hx]

theorem Allowance.later (h : N.Allowance q α) (hR : 1 < R)
    (hc : c ∈ N.feasible R (w+q) α) : N.Improves w c α := by
  apply h R hR (w+q) c hc w c
  push_cast
  linarith

theorem Allowance.same_lead (h : N.Allowance q α) (hR : 1 < R)
    (hc : c ∈ N.feasible R w α) : N.Improves w (c+2*q) α := by
  exact h R hR w c hc w _ (by linarith)

theorem Allowance.from_pair (h : N.Allowance q α) (he : N.Equivalent)
    (hR : 1 < R) (ha : 0 ≤ α) {x : Rider (Data.first d)} {y : Rider (Data.second d)}
    (hc : c ∈ N.atPair R (w+q) x y α) : N.Improves w c α := by
  rw [← (he R hR (w+q) α ha).2 x y] at hc
  exact h.later hR hc

end
end Tidal.Letter.Assembly
