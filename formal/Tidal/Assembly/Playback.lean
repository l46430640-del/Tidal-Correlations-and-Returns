import Tidal.Assembly.Shortlist
import Tidal.Bell.Late
import Tidal.Bell.Recover

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Bell
open Cluster (budget)

/-- A fixed finite list of guesses, with amplitude, exact length date n,
and both complete digital histories from round zero through n. -/
abbrev ArchiveList (R : ℕ) (p : ℕ → ℝ) (ι : Type) :=
  ℝ → ∀ n : ℕ, Archive R p n → Archive R p n → ι → ℕ

variable {δ d C σ c b ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S}
  {R J : ℕ} {p : ℕ → ℝ} {ι : Type}

def missedList (N : Assembly δ d C σ u S) (P : ArchiveList R p ι) (k : ℕ) (l : S) :=
  {ε ∈ N.changes l | let q := N.positions l ε
    N.Splits l ε ∧ q.2 < q.1 ∧
      ∀ z (r : Rider (Data.first d)) (t : Rider (Data.second d))
        (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i j,
        let X := ((N.model z l).world ε).g
        let F := archive R p q.2 (f.signal X) i
        let H := archive R p q.2 (g.signal X) j
        ∀ e, k < ((P ε q.2 F H e:ℤ)-q.1).natAbs}

abbrev Variants (R : ℕ) (p : ℕ → ℝ) (J : ℕ) (ι : Type) :=
  Starts R p J × Starts R p J × ι

def expand (A C d c b : ℝ) (J : ℕ) (P : ArchiveList R p ι) :
    Shortlist R c b (Variants R p J ι) := fun ε n F H t =>
  P ε n (recover A C d ε (budget c b ε) F t.1)
    (recover A C d ε (budget c b ε) H t.2.1) t.2.2

theorem Aligned.playback (h : N.Aligned v) (hR : 1 < R)
    (hz : Locked R p (u 0) C (Data.margin d) (Selection.record u l) J)
    (hp : ∀ᶠ a in atTop, p a ≤ price c b a) (P : ArchiveList R p ι) (k : ℕ) :
    let z := b+2*log (1/Entropy.h)+1
    let Q := expand (u 0) C (Data.margin d) c z J P
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ N.omitted Q k l → ε ∈ N.missedList P k l := by
  intro z Q
  have ha := prefix_data (N.model 0 l)
  have hb := buys (N.model 0 l) 0 hp
  have hv := (eventually_nhdsWithin_iff.mp (ha.and hb)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [hv] with ε he
  rintro ⟨_,ht,hs,hn,hq⟩
  obtain ⟨⟨hx,hy,hxy,ha⟩,hb⟩ := he ht
  have hu : Available p (N.positions l ε).2 ε (budget c z ε) := by
    refine ⟨ha,fun a h₁ h₂ => hb a h₂ ?_⟩
    change a ≤ min (N.positions l ε).1 (N.positions l ε).2-0
    rwa [Nat.sub_zero,min_eq_right hn.le]
  refine ⟨ht,hs,hn,?_⟩
  intro z' r t f g i j _ _ _ e
  have hpair := h.pairing z' l r t
  obtain ⟨h₁,h₂⟩ := h.signals ht z' r t f g
  have hf := tracked (hpair.here_all ε f) i h₁
  have hg := tracked (hpair.there_all ε (.inr ht) g) j h₂
  have h' := hq z' r t f g i j ⟨hf.start R p J,hg.start R p J,e⟩
  dsimp only [Q,expand] at h'
  rw [hz.recover hR hu hx hx (fun _ _ => rfl) hf,hz.recover hR hu hx hy hxy hg] at h'
  exact h'

end
end Tidal.Letter.Assembly
