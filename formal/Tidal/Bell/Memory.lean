import Tidal.Bell.Freeze

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter

abbrev Film (R : ℕ) (p : ℕ → ℝ) (n : ℕ) :=
  ∀ a : Fin n, Fin (Grid.places R (p a)+1) → ℤ × ℤ

def film (R : ℕ) (p : ℕ → ℝ) (n : ℕ) (X : ℝ → ℂ) : Film R p n :=
  fun a => shown R _ (Scan.phase X a)

/-- All possible initial display strings of a given duration. -/
def Starts (R : ℕ) (p : ℕ → ℝ) (J : ℕ) : Set (Film R p J) :=
  {v | ∀ a : Fin J, v a ∈ shown R (Grid.places R (p a)) '' Ioo (0:ℝ) 1}

instance (R : ℕ) (p : ℕ → ℝ) (J : ℕ) : Finite (Starts R p J) :=
  Set.Finite.pi' fun _ => finite_shown R _

variable {R J n : ℕ} {p : ℕ → ℝ} {A C d x y z ε Z : ℝ}
  {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut}

def Tracked.start (h : Tracked A C d x X i) (R : ℕ) (p : ℕ → ℝ) (J : ℕ) :
    Starts R p J :=
  ⟨film R p J X,fun a => ⟨_,h.inside a,rfl⟩⟩

theorem Tracked.agree (hx : Tracked A C d x X i) (hy : Tracked A C d y Y j)
    (he : Tape.signal R n ε Z X i = Tape.signal R n ε Z Y j) : Agree n x y := by
  intro a ha
  have ht := congrFun (congrArg Tape.lengths he) ⟨a,ha⟩
  simp only [Tape.signal,hx.lengths,hy.lengths] at ht
  exact Subtype.ext (congrArg (max 1) ht)

def Available (p : ℕ → ℝ) (n : ℕ) (ε Z : ℝ) :=
  (∀ a : ℕ, (a:ℝ) < 2*log (m ε) → a+a ≤ n) ∧
  ∀ a ≤ n, 2*log (m ε) ≤ a → p a ≤ Z

/-- Among signals with a common calibrated tape, the initial
displays are the only extra information in the entire film. -/
theorem Locked.film (hz : Locked R p A C d z J)
    (ht : Available p n ε Z) (hR : 1 < R)
    (hp : Point z) (hx : Point x) (hy : Point y) (ha : Agree n z x)
    (hf : Tracked A C d x X i) (hg : Tracked A C d y Y j)
    (he : Tape.signal R n ε Z X i = Tape.signal R n ε Z Y j)
    (hs : hf.start R p J = hg.start R p J) :
    Bell.film R p (n+1) X = Bell.film R p (n+1) Y := by
  funext a
  by_cases hb : a.val < J
  · exact congrFun (congrArg Subtype.val hs) ⟨a,hb⟩
  have hj := le_of_not_gt hb
  rcases lt_or_ge (a.val:ℝ) (2*log (m ε)) with hu|hu
  · have hv := ht.1 a hu
    have hb : Agree n z y := fun k hk => (ha k hk).trans (hf.agree hg he k hk)
    have hx' := (Watch.diameter (hp.iter _) (hx.iter _) (ha.shift hv)).trans (Grid.decay ..)
    have hy' := (Watch.diameter (hp.iter _) (hy.iter _) (hb.shift hv)).trans (Grid.decay ..)
    exact (hz _ hj x hx' _ (hf.samples a)).trans (hz _ hj y hy' _ (hg.samples a)).symm
  funext j
  have h₀ : 0 < log R := log_pos (by exact_mod_cast hR)
  have hw : Grid.places R (p a) ≤ Grid.places R Z :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (ht.2 a (Nat.le_of_lt_succ a.isLt) hu) h₀.le)
  have h := congrFun (congrFun (congrArg Tape.numbers he) a)
    ⟨j.val,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hw)⟩
  simpa only [Tape.signal,Tape.codes,if_pos hu,Bell.film,shown] using h

end
end Tidal.Bell
