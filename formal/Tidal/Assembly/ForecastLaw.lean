import Tidal.Assembly.PriceWindow
import Tidal.Assembly.Third
import Tidal.Assembly.Optimal
import Tidal.Assembly.MeasuredError

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

open Balance (critical index)

variable {δ d C σ α c : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {R w j : ℕ} {F : Set ℝ}

/-- All positive tolerances below one half. The price is open,
whereas the tolerated error includes its lower endpoint. -/
def ForecastLaw (N : Assembly δ d C σ u S) :=
  ∀ α ∈ Ioo (0:ℝ) (1/2), ∀ w : ℕ, N.ExactPrice w α (2*((w:ℝ)+index α))

theorem Aligned.forecastLaw (h : N.Aligned v) (hu : N.Optimal) (he : N.Equivalent)
    (hl : N.Obstruction) (ht : N.TripleLoss) (hm : MeasurableSet S) (hp : 0 < volume S) :
    N.ForecastLaw := by
  intro α ha w
  have hj := Balance.index_pos ha
  have hq := (Balance.index_le ha.1 (j := index α)).mp le_rfl
  rw [Balance.critical_eq hj] at hq
  apply he.exactPrice ha.1.le
  · intro R hR c hc
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hlow := ((Balance.index_eq ha.1).mp hk).2
    rw [hk,Nat.cast_succ,← add_assoc]
    change 2*((w:ℝ)+k+1) < c
    by_cases h₀ : k = 0
    · rw [h₀,Nat.cast_zero,add_zero]
      exact h.strict hl hp hR ha hc
    have hk' : 0 < k := Nat.pos_of_ne_zero h₀
    rw [Balance.critical_eq hk'] at hlow
    exact h.lower_price ht hm hp hR hk' ⟨ha.1,hlow⟩ hc
  exact fun _ hR _ hc => h.attain hu hR hj hq hc

theorem ForecastLaw.step (h : N.ForecastLaw)
    (ha : α ∈ Ico (Warning.error (j+1)) (critical j)) (w : ℕ) :
    N.ExactPrice w α (2*((w:ℝ)+(j+1:ℕ))) := by
  have hp := (Balance.price_pos (Nat.succ_pos j)).trans_le ha.1
  have hh : α < 1/2 := ha.2.trans_le (Balance.decreasing.antitone (Nat.zero_le _))
  rw [← (Balance.index_eq hp).mpr ha]
  exact h α ⟨hp,hh⟩ w

theorem ForecastLaw.critical (h : N.ForecastLaw) (hj : 0 < j) (w : ℕ) :
    N.ExactPrice w (Warning.error j) (2*((w:ℝ)+j)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact h.step ⟨le_rfl,Balance.decreasing (Nat.lt_succ_self k)⟩ w

/-- Every intermediate display model has the same open price range. -/
theorem ForecastLaw.prices (h : N.ForecastLaw) (hR : 1 < R)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hf : N.Prices R w α F) :
    F = Ioi (2*((w:ℝ)+index α)) := by
  obtain ⟨hu,hi,_⟩ := h α ha w R hR
  exact (hf.2.trans (le_of_eq hu)).antisymm ((le_of_eq hi.symm).trans hf.1)

/-- The minimum error is attained even at the right endpoint. -/
theorem ForecastLaw.minimum (h : N.ForecastLaw) (hR : 1 < R) (hj : 0 < j)
    (hc : c ∈ Ioc (2*((w:ℝ)+j)) (2*((w:ℝ)+j+1)))
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hf : N.Prices R w α F) :
    c ∈ F ↔ Warning.error j ≤ α := by
  rw [h.prices hR ha hf,mem_Ioi,← Balance.critical_eq hj,← Balance.index_le ha.1]
  constructor
  · intro h'
    by_contra! hi'
    have hh : (j:ℝ)+1 ≤ ↑(index α) := by exact_mod_cast hi'
    linarith only [hc.2,h',hh]
  intro h'
  linarith only [hc.1,Nat.cast_le (α := ℝ) |>.mpr h']

/-- A one-era trade at arbitrary tolerance and with arbitrary
radices on the two experiments. -/
theorem ForecastLaw.gain (h : N.ForecastLaw) (hR : 1 < R)
    (ha : α ∈ Ioo (0:ℝ) (1/2)) (hf : N.Prices R w α F) (hc : c ∈ F)
    {W : ℕ} {r : ℝ} (hr : c-2*w+2 ≤ r-2*W) :
    ∃ β ∈ Ioo (0:ℝ) (α/2), ∀ B : ℕ, 1 < B → r ∈ N.independent B W β := by
  have hj := Balance.index_pos ha
  have hq := (Balance.index_le ha.1 (j := index α)).mp le_rfl
  rw [Balance.critical_eq hj] at hq
  have ht := hf.2 hc
  rw [(h α ha w R hR).1,mem_Ioi] at ht
  have h₀ := (Balance.double_gain hj).trans_le hq
  refine ⟨_,⟨Balance.price_pos (Nat.succ_pos (index α)),by linarith only [h₀]⟩,?_⟩
  intro B hB
  rw [(h.critical (Nat.succ_pos (index α)) W B hB).2.1,mem_Ioi,Nat.cast_succ]
  linarith only [ht,hr]

/-- The obstruction counts changes on which even the most favorable
choice of launches fails. With the full archive, prescribe only
the second launch before varying the base. -/
def SharpLoss (N : Assembly δ d C σ u S) :=
  ∀ R : ℕ, 1 < R → ∀ w j : ℕ, ∀ c ≤ 2*((w:ℝ)+j+1), ∀ α ∈ Ioo (0:ℝ) (critical j),
    N.CommonLoss R w c α ∧ N.FixedLoss R w c α

theorem Aligned.sharpLoss (h : N.Aligned v) (hd : 0 < Data.margin d)
    (hm : MeasurableSet S) (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u)
    (hl : N.Obstruction) (ht : N.TripleLoss) (hr : N.Replay) : N.SharpLoss := by
  intro R hR w j c hc α ha
  have ho : N.Forced R w c α := by
    cases j with
    | zero =>
      rw [Nat.cast_zero,add_zero] at hc
      exact hl.forced hm hR hc ha
    | succ j => exact ht.forced hm hR (Nat.succ_pos j) hc ha.2
  exact ⟨fun b => ⟨fun P => ho.calibrated P b,fun _ hp P => ho.replay hr hR P hp⟩,
    h.fixedLoss hd hm hs hf hR ho⟩

end
end Tidal.Letter.Assembly
