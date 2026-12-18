import Tidal.Assembly.Exposure
import Tidal.Scale.CommonStep
import Tidal.Scale.Signals

open Set Filter Topology Real
namespace Tidal.Letter.Assembly
noncomputable section
open Crossover BianchiIX Entropy Tides Sensor

variable {δ d C σ ε : ℝ} {u : Flux.Base} {S : Set ℝ} {w : ℕ → ℕ → ℝ}
    {A : Assembly δ d C σ u S} {l m : S}

def positions (A : Assembly δ d C σ u S) (l : S) (ε : ℝ) :=
  let x := Selection.record u l
  let y := Selection.record u (A.rate l ε)
  (gap x y,Echo.splitAt x y)

def Splits (A : Assembly δ d C σ u S) (l : S) (ε : ℝ) :=
  ∀ c (x : Rider (Data.first d)) (y : Rider (Data.second d)),
  ∀ (f : Axes (A.west l x)) (t : Axes (A.series l y ε)) (i j : ℕ → Scan.Cut),
    let g := ((A.model c l).world ε).g
    let X := f.signal g
    let Y := t.signal g
    First (fun n => Scan.word X i n ≠ Scan.word Y j n) (A.positions l ε).1 ∧
      First (fun n => Scan.lengths X i n ≠ Scan.lengths Y j n) (A.positions l ε).2

/-- The reports at the second rate can reproduce both exact inputs
from the first, at any common sampling index. -/
def Imitates (A : Assembly δ d C σ u S) (w : ℕ → ℕ → ℝ) (l m : S) (ε : ℝ) :=
  ∀ c (i : ℕ) (μ : ℝ), 0 < μ → ∀ p B, Subquadratic p → (∀ t, 0 < B t) →
  ∀ (x : Rider (Data.first d)) (y : Rider (Data.second d)),
  ∀ (f : Axes (A.west l x)) (t : Axes (A.series l y ε)),
    let g := ((A.model c l).world ε).g
    let X := f.signal g
    let Y := t.signal g
    ∃ (x' : Rider (Data.first d)) (y' : Rider (Data.second d)) (M N : Mat),
      let b := A.west m x'
      let r := A.series m y'
      let g' := ((A.model c m).world ε).g
      (A.model c m).Pairing w x'.x y'.x x'.v y'.v b r ∧
      Actual g' b ∧ Actual g' (r ε) ∧
      Report M b i (X ((A.west l x).beat i)) μ p B ∧
      Report N (r ε) i (Y ((A.series l y ε).beat i)) μ p B ∧
      Dial.q M-1 = Scan.phase X i ∧ Dial.q N-1 = Scan.phase Y i

private theorem identical {A₀ a : ℝ} {b : Logbook A₀ C a} {g} {f : Axes b}
    (r : Readings g f) (h : Actual g b) {i : ℕ} {M : Mat}
    (he : special M = f.signal g (b.beat i)) :
    Dial.q M-1 = Scan.phase (f.signal g) i := by
  have hv := (r.crossings _ (b.beat_in i)).1.mpr ⟨i,rfl⟩
  have hn : f.signal g (b.beat i) ≠ 0 :=
    fun hh => (zero_lt_one.trans hv.2).ne' (congrArg Complex.re hh)
  rw [Scan.phase,r.stamps,Logbook.stamp,← h.bit_input,same_shape M (he.symm ▸ hn),
    he,Axes.signal,← same_shape _ hn]

theorem Aligned.imitates (h : A.Aligned w)
    (hl : ε ∈ A.changes l) (hm : ε ∈ A.changes m) : A.Imitates w l m ε := by
  intro c i μ hμ p B hp hB x y f t g X Y
  obtain ⟨x',y',M,N,hq,ha,hb,hM,hN⟩ := h.targets c m hm i
    (X ((A.west l x).beat i)) (Y ((A.series l y ε).beat i)) hμ hp hB
  have hs := h.pairing c l x y
  exact ⟨x',y',M,N,hq,ha,hb,hM,hN,
    identical (hs.here_all ε f) (hs.here ε).toActual hM.2.2.1,
    identical (hs.there_all ε (.inr hl) t) (hs.there ε (.inr hl)).toActual hN.2.2.1⟩

def Far (a b : ℕ × ℕ) (k : ℕ) :=
  (a.1+k < b.1 ∧ a.2+k < b.2) ∨ (b.1+k < a.1 ∧ b.2+k < a.2)

/-- Even knowing the amplitude, no answer from the same two numbers
can be within k of both experiments, for either chosen index. -/
theorem Far.miss {a b : ℕ × ℕ} {k : ℕ} (h : Far a b (2*k)) (i j : ℕ) :
    (k < ((i : ℤ)-a.1).natAbs ∨ k < ((i : ℤ)-b.1).natAbs) ∧
    (k < ((j : ℤ)-a.2).natAbs ∨ k < ((j : ℤ)-b.2).natAbs) := by
  unfold Far at h
  omega

/-- Two fixed base rates suffice. The common step may be restricted
to any further set of right density one. Both integer differences are
unbounded on the indistinguishable trials. -/
def Ambiguity (A : Assembly δ d C σ u S) (w : ℕ → ℕ → ℝ) :=
  ∀ l, ∀ s ∈ A.changes l, let m := A.rate l s
    ∀ D, RightFull D → ∀ k : ℕ, ∃ᶠ ε in 𝓝[>] 0,
      ε ∈ D ∧ ε ∈ A.changes l ∧ ε ∈ A.changes m ∧ A.Splits l ε ∧ A.Splits m ε ∧
      Far (A.positions l ε) (A.positions m ε) k ∧ A.Imitates w l m ε ∧ A.Imitates w m l ε

theorem Aligned.splits (h : A.Aligned w) (he : ε ∈ A.changes l)
    (hg : Alert.split Prod.fst (Selection.record u l) (Selection.record u (A.rate l ε))
      (A.positions l ε).1)
    (hn : Alert.split Prod.snd (Selection.record u l) (Selection.record u (A.rate l ε))
      (A.positions l ε).2) : A.Splits l ε := by
  intro c x y f t i j
  have z := h.pairing c l x y
  have hb := z.here_all ε f
  have hr := z.there_all ε (.inr he) t
  dsimp only
  rw [hb.bits,hr.bits,hb.digits,hr.digits,Logbook.word_eq,Logbook.word_eq,
    Logbook.digits,Logbook.digits]
  exact ⟨hg,hn⟩

private theorem dates (h : A.Aligned w) (l : S) :
    ∀ᶠ ε in 𝓝[A.changes l] 0,
      let x := Selection.record u l
      let y := Selection.record u (A.rate l ε)
      A.Splits l ε ∧ differs x y (gap x y) ∧ digit x (Echo.splitAt x y) ≠ digit y (Echo.splitAt x y) := by
  obtain ⟨H,_,hH⟩ := (A.forecast l 0 one_pos).known
  filter_upwards [self_mem_nhdsWithin,hH H le_rfl] with ε he ht
  obtain ⟨_,hg,hn,_⟩ := ht
  exact ⟨h.splits he hg hn,hg.1,hn.1⟩

theorem Aligned.ambiguity (h : A.Aligned w) (hc : A.Precision) : A.Ambiguity w := by
  intro l s hs m D hD k
  let H := D ∩ (A.changes l ∩ A.changes m)
  have hh : RightFull H :=
    Streak.full_inter hD (Streak.full_inter (h.full l).2.2 (h.full m).2.2)
  have supply (r : S) (hr : H ⊆ A.changes r) :
      Scale.Supply (u 0) σ r S H (Selection.record u) := by
    refine ⟨hc.chart,r.2,hh,fun e he => ?_⟩
    rw [← A.rate_mem (hr he)]
    exact (A.rate r e).2
  have hl : H ⊆ A.changes l := fun _ he => he.2.1
  have hm : H ⊆ A.changes m := fun _ he => he.2.2
  have hp := ((A.model 0 l).selection.law.perturbed s hs).joint.joint
  have ht := Scale.common_step (supply l hl) (supply m hm) hp k
  have ht₀ : ∀ᶠ ε in 𝓝[H] (0:ℝ), ε ∈ H := self_mem_nhdsWithin
  refine ((ht.and_eventually (ht₀.and
      (((dates h l).filter_mono (nhdsWithin_mono 0 hl)).and
        ((dates h m).filter_mono (nhdsWithin_mono 0 hm))))).mono ?_).filter_mono
    (nhdsWithin_mono 0 (hl.trans (h.full l).2.1))
  rintro ε ⟨h₀,he,⟨h₁,h₂,h₃⟩,h₄,h₅,h₆⟩
  have ha := hl he
  have hb := hm he
  refine ⟨he.1,ha,hb,h₁,h₄,?_,h.imitates ha hb,h.imitates hb ha⟩
  rw [← A.rate_mem ha,← A.rate_mem hb] at h₀
  exact h₀.imp (fun g => g.delay h₅ h₆) (fun g => g.delay h₂ h₃)

end
end Tidal.Letter.Assembly
