import Tidal.Assembly.Priority

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Crossover
open scoped Classical

/-- Online strategies know the amplitude and the recorded past, but
neither the base nor a deadline. The first output is irrevocable. -/
abbrev Strategy := ℝ → ∀ n d, Tape n d → Tape n d → Option (ℕ × ℕ)

namespace Online

variable {n a d w p R : ℕ} {ε Z : ℝ} {X Y : ℝ → ℂ}
  {i k : ℕ → Scan.Cut} {P : Strategy} {q : ℕ × ℕ} {j : Fin 2}

def run (P : Strategy) (R : ℕ) (ε Z : ℝ)
    (X Y : ℝ → ℂ) (i k : ℕ → Scan.Cut) (a : ℕ) :=
  P ε a _ (Tape.signal R a ε Z X i) (Tape.signal R a ε Z Y k)

def Timely (f : ℕ → Option (ℕ × ℕ)) (w : ℕ) (q : ℕ × ℕ) :=
  ∃ a, a+w ≤ min q.1 q.2 ∧ f a = some q ∧ ∀ b < a, f b = none

/-- Replay a causal strategy up to a specified round. Values outside
the available history are immaterial. -/
def take (a : ℕ) (F : Tape n d) : Tape a d :=
  if ha : a ≤ n then
    ⟨fun t => F.bits (Fin.castLE (Nat.succ_le_succ ha) t),
     fun t => F.lengths (Fin.castLE ha t),
     fun t => F.numbers (Fin.castLE (Nat.succ_le_succ ha) t)⟩
  else ⟨fun _ => false,fun _ => 0,fun _ _ => 0⟩

theorem take_signal (ha : a ≤ n) :
    take a (Tape.signal R n ε Z X i) = Tape.signal R a ε Z X i := by
  rw [take,dif_pos ha]
  rfl

def heard (n : ℕ) (v : ℕ → Option (ℕ × ℕ)) :=
  if h : ∃ q, ∃ a ≤ n, v a = some q ∧ ∀ b < a, v b = none then h.choose else (0,0)

/-- The first announcement is determined by any sufficiently long prefix. -/
theorem Timely.heard {f v : ℕ → Option (ℕ × ℕ)} (h : Timely f w q)
    (hn : min q.1 q.2 ≤ n+w) (hv : ∀ a ≤ n, v a = f a) : Online.heard n v = q := by
  obtain ⟨a,ha,hq,hb⟩ := h
  have h₁ : a ≤ n := by omega
  have he : v a = some q := (hv _ h₁).trans hq
  have hh (b) (ht : b < a) : v b = none := (hv _ (ht.le.trans h₁)).trans (hb b ht)
  have hu : ∃ u, ∃ a ≤ n, v a = some u ∧ ∀ b < a, v b = none := ⟨q,a,h₁,he,hh⟩
  rw [Online.heard,dif_pos hu]
  obtain ⟨b,_,ht,hr⟩ := hu.choose_spec
  rcases lt_trichotomy b a with ht'|rfl|ht'
  · cases ((hh _ ht').symm.trans ht)
  · exact Option.some.inj (ht.symm.trans he)
  cases ((hr _ ht').symm.trans he)

def replay (P : Strategy) (ε : ℝ) (F H : Tape n d) : ℕ × ℕ :=
  heard n fun a => P ε a d (take a F) (take a H)

theorem Timely.replay (h : Timely (run P R ε Z X Y i k) w q)
    (hn : min q.1 q.2 ≤ n+w) :
    Online.replay P ε (Tape.signal R n ε Z X i) (Tape.signal R n ε Z Y k) = q := by
  unfold Online.replay
  apply h.heard hn
  intro a ha
  rw [take_signal ha,take_signal ha]
  rfl

def ballot (P : Strategy) : DecideFirst := fun ε _ _ _ F H =>
  let q := replay P ε F H
  if q.1 < q.2 then
    ⟨fun j => if j = 0 then 1 else 0,by intro; split <;> norm_num,by simp⟩
  else ⟨fun j => if j = 0 then 0 else 1,by intro; split <;> norm_num,by simp⟩

theorem Timely.ballot (h : Timely (run P R ε Z X Y i k) w q)
    (ho : Cluster.Order j (n+w) q.1 q.2) (p : ℕ) :
    (Online.ballot P ε p n _ (Tape.signal R n ε Z X i) (Tape.signal R n ε Z Y k)).chance j = 1 := by
  have hn : min q.1 q.2 ≤ n+w := by unfold Cluster.Order at ho; split at ho <;> omega
  simp only [Online.ballot,h.replay hn]
  unfold Cluster.Order at ho
  split at ho <;> rename_i hj
  · simp [hj,show q.1 < q.2 by omega]
  simp [hj,show ¬q.1 < q.2 by omega]

def guess (P : Strategy) : Rule := fun ε _ _ F H =>
  let g := (replay P ε F H).1
  ⟨fun t => if t = g then 1 else 0,by intro; split <;> norm_num,
    by intro I; simp; split <;> norm_num⟩

theorem Timely.guess (h : Timely (run P R ε Z X Y i k) w q) :
    (Online.guess P ε (q.2-w) _ (Tape.signal R (q.2-w) ε Z X i)
      (Tape.signal R (q.2-w) ε Z Y k)).hits q.1 0 = 1 := by
  have hn : min q.1 q.2 ≤ q.2-w+w := by omega
  simp [Online.guess,Guess.hits,h.replay hn]

end Online

namespace Assembly

/-- First output succeeds on every realized pair of traces. -/
def Success {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}
    (N : Assembly δ d C σ u S) (P : Strategy) (R w : ℕ) (l : S) (ε Z : ℝ) :=
  ε ∈ N.changes l ∧ N.Splits l ε ∧
    ∀ c (r : Rider (Data.first d)) (t : Rider (Data.second d))
      (f : Axes (N.west l r)) (g : Axes (N.series l t ε)) i k,
      let X := ((N.model c l).world ε).g
      Online.Timely (Online.run P R ε Z (f.signal X) (g.signal X) i k) w (N.positions l ε)

end Assembly
end
end Tidal.Letter
