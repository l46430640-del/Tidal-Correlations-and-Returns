import Tidal.Assembly.Certificate
import Tidal.Assembly.Patience
import Tidal.Bell.Assurance

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {δ d C σ c b B η ε α : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S} {R w k L J : ℕ}

/-- Actual reports with arbitrary changes of launch, observer and
rounding. Only the final precision has a lower bound. -/
theorem Supplied.timely {p Z X Y : ℕ → ℝ} (h : N.Supplied B η J w p l ε)
    (hu : Bell.Reliable (u 0) C (Data.margin d) B η J)
    (hz : p (N.due w l ε) ≤ Z (N.due w l ε))
    (hm : ∀ a ≤ N.due w l ε, (N.model c l).Images η B ε a (X a) (Y a))
    (hR : 1 < R) (i j : ℕ → Bool) :
    Online.Timely (fun a => Bell.read J a (Z a)
      (Grid.read R (Z a) (i a) (X a)) (Grid.read R (Z a) (j a) (Y a))) w (N.positions l ε) :=
  h.2.2.timely hu hz
    (fun a ha => Grid.rounded hR ((hm a ha).values (.inr h.1)).1 le_rfl (i a))
    (fun a ha => Grid.rounded hR ((hm a ha).values (.inr h.1)).2 le_rfl (j a))

/-- Any surplus tending to infinity buys an unbounded lead. The
certificates persist at every fixed distance from the first split. -/
def Diverging (N : Assembly δ d C σ u S) (B η : ℝ) (J : ℕ) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ b : ℝ, ∀ f : ℕ → ℝ, Tendsto f atTop atTop →
      ∃ V ⊆ N.changes a, MeasurableSet V ∧ RightFull V ∧
        ∀ w, ∀ᶠ ε in 𝓝[V] 0, N.Supplied B η J w (Bell.drifting f b) a ε

theorem Lag.diverging (hg : N.Lag) (ht : N.Prepares)
    (hc : N.Precision) (hη : 0 < η) : N.Diverging B η J := by
  filter_upwards [ht] with l hl
  obtain ⟨hl,hv⟩ := hl
  let a : S := ⟨l,hl⟩
  obtain ⟨U,hU,hu,hd,hh⟩ := hv 3 (by norm_num)
  refine ⟨hl,fun b f hf => ?_⟩
  suffices ∃ V ⊆ U, MeasurableSet V ∧ RightFull V ∧
      ∀ w, ∀ᶠ ε in 𝓝[V] 0, N.Supplied B η J w (Bell.drifting f b) a ε by
    obtain ⟨V,hV,hv⟩ := this
    exact ⟨V,hV.trans hU,hv⟩
  apply hg.advance hc hU hu hd
  intro n w
  let c := 2*((w+n:ℕ):ℝ)+3
  have he := nhdsWithin_mono (0:ℝ) hU
  filter_upwards [self_mem_nhdsWithin,hh w (w+n) (Deadline.extraFee n)
    (Deadline.extraFee_pos n) (b+2*log (1/Entropy.h)-1) B η hη,
    (supply (N := N) (B := B) (η := η) J w n n a c b).filter_mono he,
    ((Bell.later (N.model 0 a) w).eventually (Bell.dominates hf c b)).filter_mono he]
    with ε ha hs ht hp hl hk
  exact (ht (hU ha) hs.1 hs.2 hl (Nat.lt_succ_of_le hk)).mono hp

/-- Choose the calibration round once for the instrument. The same
reader, with no deadline input, attains all the warning bounds. -/
def Universal (N : Assembly δ d C σ u S) :=
  ∀ B, ∀ η > 0, ∃ J, Bell.Reliable (u 0) C (Data.margin d) B η J ∧
    N.Offers B η J ∧ N.Diverging B η J

theorem Lag.universal (hg : N.Lag) (hd : 0 < Data.margin d)
    (ht : N.Prepares) (hc : N.Precision) : N.Universal := by
  intro B η hη
  obtain ⟨J,hJ⟩ := Bell.reliable (u 0) C hd hη B
  exact ⟨J,hJ,hg.offers ht hc hη,hg.diverging ht hc hη⟩

end
end Tidal.Letter.Assembly
