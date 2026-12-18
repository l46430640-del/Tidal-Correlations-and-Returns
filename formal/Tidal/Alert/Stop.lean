import Tidal.Alert.Slot

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)

variable {b : ℝ}
variable {ι α : Type} {l : Filter ι} {f : Bool × ℕ → α}
  {x y u : ι → ℝ} {n d : ι → ℕ} {S : Set ℝ}

/-- Independent of the logs of the expansion rates and of any
constants for the section. -/
def successes (f : Bool × ℕ → α) (b : ℝ) (A : ℕ) (p q : ℕ → ℝ) :=
  {a | A ≤ a ∧ yes f (p a) (q a) (power b a)}

structure Report (f : Bool × ℕ → α) (x m b K : ℝ) (A n a : ℕ) (p q : ℕ → ℝ) : Prop where
  first : IsLeast (successes f b A p q) a
  before : a < n
  lower : log (m-K*log m)/b < a
  upper : a ≤ slot b K m
  narrow : slot b K m ≤ a+1
  correct : ∀ j, Found f (p a) (q a) (exp (-power b a)) j → a+j = n
  contrast : |time x a-log |p a-q a|-m| ≤ K

def Automatic (f : Bool × ℕ → α) (x y m b K : ℝ) (A n : ℕ) :=
  ∀ p q : ℕ → ℝ, (∀ a ∈ Icc A (slot b K m), Input x y a (p a) (q a) (power b a)) →
    ∃ a, Report f x m b K A n a p q

theorem Comparison.stop (c : Comparison l S f x y u n d) (hb : 0 < b) :
    ∃ H > 0, ∀ K ≥ H, ∀ A, ∀ᶠ i in l, Automatic f (x i) (y i) (u i) b K A (n i) := by
  obtain ⟨L,hL,hp⟩ := c.rate
  have hF : 0 < factor b := by unfold factor; have := hpos; positivity
  refine ⟨L+factor b,add_pos hL hF,fun K h A => ?_⟩
  have hK := (add_pos hL hF).trans_le h
  filter_upwards [hp,c.early hb hK,c.late.eventually (slot_bounds hb hK),
    (slot_late hb hK).comp c.late |>.eventually (eventually_ge_atTop A)]
    with i hp he hm ha p q hq
  let w := slot b K (u i)
  have hs : w ∈ successes f b A p q := by
    refine ⟨ha,((hp w he.1).compare _ _ _ (hq w ⟨ha,le_rfl⟩)).sufficient ?_⟩
    have h₁ : L*log (u i) ≤ K*log (u i) :=
      mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hF.le).trans h) (zero_le_one.trans hm.1)
    exact (add_le_add_right h₁ _).trans ((slot_enough hb K (u i)).trans
      (le_add_of_nonneg_left (Watch.time_nonneg ..)))
  let a := sInf (successes f b A p q)
  have hh : IsLeast (successes f b A p q) a :=
    ⟨Nat.sInf_mem ⟨w,hs⟩,fun _ he => Nat.sInf_le he⟩
  have hw : a ≤ w := hh.2 hs
  have hv := hp a (hw.trans_lt he.1)
  have ht := hv.compare _ _ _ (hq a ⟨hh.1.1,hw⟩)
  obtain ⟨hu,hj⟩ := ht.necessary hh.1.2
  have hl : log (u i-K*log (u i))/b < a := by
    rw [div_lt_iff₀ hb,mul_comm _ b,log_lt_iff_lt_exp hm.2.1]
    unfold power at hu
    linarith only [hu,he.2 a hw,le_mul_of_one_le_right hL.le hm.1,
      mul_le_mul_of_nonneg_right h (zero_le_one.trans hm.1)]
  refine ⟨a,hh,hv.before,hl,hw,?_,ht.correct,hj.trans ((le_add_of_nonneg_right hF.le).trans h)⟩
  have hu : (slot b K (u i):ℝ) < ((a+2:ℕ):ℝ) := by
    push_cast
    linarith only [hm.2.2.2,hl]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hu)

end
end Tidal.Alert
