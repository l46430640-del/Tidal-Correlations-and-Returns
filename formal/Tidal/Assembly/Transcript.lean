import Tidal.Assembly.Trial
import Tidal.Assembly.Frontier

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy Deviation Crossover

/-- A common transcript up to mark i. It includes the current bit
and scalar, but only lengths which have already ended. -/
def Scan.Transcript (R : ℕ) (X : ℝ → ℂ) (x ε Z : ℝ) (i : ℕ) :=
  (∀ t, (∀ j ≤ i, Scan.word X t j = bits x j) ∧
    ∀ j < i, Scan.lengths X t j = digit x j) ∧
  ∀ a ≤ i, 2*log (m ε) ≤ a →
    Grid.Coincide R Z (gaussMap^[a] x) (Scan.phase X a) (i-a)

namespace Assembly

variable {δ d C σ B η b Z ε x y z v : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {i k R : ℕ}

def Displays (R : ℕ) (A C d B η ε Z x y : ℝ) (i : ℕ) :=
  Rival.History x y i ∧ ∀ a ≤ i, 2*log (m ε) ≤ a → ∀ P,
    Alert.Value A C d B η y a P → Grid.Coincide R Z (gaussMap^[a] x) P (i-a)

def Inputs (N : Assembly δ d C σ u S) (R : ℕ) (l : S) (ε Z x y : ℝ) (i : ℕ) :=
  ∀ c (s : Rider (Data.first d)) (r : Rider (Data.second d)),
    ∀ (f : Axes (N.west l s)) (t : Axes (N.series l r ε)),
      let g := ((N.model c l).world ε).g
      Scan.Transcript R (f.signal g) x ε Z i ∧ Scan.Transcript R (t.signal g) y ε Z i

def SameInput (N : Assembly δ d C σ u S) (R : ℕ) (l : S) (ε b x : ℝ) (i : ℕ) :=
  N.Inputs R l ε (2*Streak.level 1 ε+b) x x i

theorem Aligned.inputs (h : N.Aligned w) {l : S} (he : ε ∈ N.changes l)
    (hx : Point x) (hy : Point y)
    (hl : Displays R (u 0) C (Data.margin d) B η ε Z x (Selection.record u l) i)
    (hr : Displays R (u 0) C (Data.margin d) B η ε Z y
      (Selection.record u (N.rate l ε)) i) :
    N.Inputs R l ε Z x y i := by
  intro c s r f t g
  have p := h.pairing c l s r
  have hv (a) := (p.bit_images η B (.inr he) a f t).values (.inr he)
  have ht {a z : ℝ} {e : Logbook (u 0) C a} {q : Axes e}
      (hq : Readings g q) (ha : Base a) (hz : Point z)
      (hm : Displays R (u 0) C (Data.margin d) B η ε Z z a i)
      (hp : ∀ j, Alert.Value (u 0) C (Data.margin d) B η a j
        (Ranks.decode (q.signal g (e.beat j)).re)) :
      Scan.Transcript R (q.signal g) z ε Z i := by
    constructor
    · intro j
      rw [hq.bits,hq.digits,e.word_eq,e.digits]
      exact ⟨fun _ hj => (hm.1.2 _ hj).symm,fun _ hj =>
        (Streak.matching hz ha.typical.1 hm.1.1 hj).symm⟩
    intro j hj hm'
    rw [Scan.phase,hq.stamps,Logbook.stamp]
    exact hm.2 _ hj hm' _ (hp j)
  exact ⟨ht (p.here_all ε f) (N.model 0 l).selection.law.base hx hl (fun a => (hv a).1),
    ht (p.there_all ε (.inr he) t) (N.model 0 (N.rate l ε)).selection.law.base hy hr
      (fun a => (hv a).2)⟩

theorem Aligned.transcript (h : N.Aligned w) {l : S} (he : ε ∈ N.changes l)
    (hc : Rival.Collision R (u 0) C (Data.margin d) B η b ε x y z v i k)
    (hx : Base x) (hl : Selection.record u l ∈ ({x,y,z,v} : Set ℝ))
    (hr : Selection.record u (N.rate l ε) ∈ ({x,y,z,v} : Set ℝ)) :
    N.SameInput R l ε b x i := by
  have ht {t} (ht : t ∈ ({x,y,z,v} : Set ℝ)) :
      Displays R (u 0) C (Data.margin d) B η ε (2*Streak.level 1 ε+b) x t i :=
    ⟨hc.past _ ht,fun a ha hm => hc.readings a ha hm _ ht⟩
  exact h.inputs he hx.typical.1 hx.typical.1 (ht hl) (ht hr)

end Assembly
end
end Tidal.Letter
