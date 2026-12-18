import Tidal.Assembly.Memory
import Tidal.Assembly.EveryLaunch

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell (Archive archive price)

variable {δ d C σ c b ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {R n a w : ℕ} {p : ℕ → ℝ}
  {X Y : ℝ → ℂ} {i j : ℕ → Scan.Cut} {q : ℕ × ℕ}

/-- This causal instrument can retain all digital displays, even from
before calibration. It may know the amplitude. -/
abbrev Recorder (R : ℕ) (p : ℕ → ℝ) :=
  ℝ → ∀ a, Archive R p a → Archive R p a → Option (ℕ × ℕ)

def observe (P : Recorder R p) : Trial :=
  fun ε X Y i j a => P ε a (archive R p a X i) (archive R p a Y j)

def shorten (ha : a ≤ n) (F : Archive R p n) : Archive R p a :=
  ⟨fun t => F.bits (Fin.castLE (Nat.succ_le_succ ha) t),
    fun t => F.lengths (Fin.castLE ha t),
    fun t => F.numbers (Fin.castLE (Nat.succ_le_succ ha) t)⟩

def rerun (P : Recorder R p) (ε : ℝ) (n : ℕ) (F H : Archive R p n) (a : ℕ) :=
  if ha : a ≤ n then P ε a (shorten ha F) (shorten ha H) else none

theorem rerun_eq (P : Recorder R p) (ha : a ≤ n) :
    rerun P ε n (archive R p n X i) (archive R p n Y j) a = observe P ε X Y i j a := by
  rw [rerun,dif_pos ha]
  rfl

def consult (P : Recorder R p) : ArchiveList R p Unit := fun ε n F H _ =>
  (Online.heard n (rerun P ε n F H)).1
theorem consult_exact {P : Recorder R p} (h : Online.Timely (observe P ε X Y i j) w q) :
    consult P ε q.2 (archive R p q.2 X i) (archive R p q.2 Y j) () = q.1 := by
  unfold consult
  apply congrArg Prod.fst
  apply h.heard ((min_le_right ..).trans (Nat.le_add_right ..))
  exact fun _ ha => rerun_eq P ha

theorem MemoryLimit.causal (h : N.MemoryLimit) (hR : 1 < R)
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) (P : Recorder R p) (w : ℕ) :
    ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, ∃ ρ > (0:ℝ), ∃ᶠ r in 𝓝[>] (0:ℝ),
      ENNReal.ofReal (ρ*r) ≤ volume (Ioo 0 r ∩ N.defeated (observe P) w ⟨l,hl⟩) := by
  filter_upwards [h R hR p c b hp Unit inferInstance (consult P) 0] with l hl
  obtain ⟨hl,ρ,h₁,h₂⟩ := hl
  refine ⟨hl,ρ,h₁,h₂.mono fun _ hr => hr.trans (measure_mono ?_)⟩
  rintro ε ⟨he,ht,hs,_,hq⟩
  refine ⟨he,ht,hs,?_⟩
  intro z r t f g i j _ hv
  have hh := hq z r t f g i j ()
  dsimp only at hh
  rw [consult_exact hv] at hh
  simp at hh

end
end Tidal.Letter.Assembly
