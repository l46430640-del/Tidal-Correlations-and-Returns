import Tidal.Streak.Scale

open Set Filter Topology Real
namespace Tidal.Streak
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)

open Letter
variable {E D : Set ℝ} {f : ℝ → ℝ} {l ε s : ℝ} {i : ℕ}

def duration (s : ℝ) := ⌈s/rate⌉₊

theorem Burst.window {q : ℕ → ℝ} {U V : ℕ → Bool} {R H : ℕ → ℕ}
    (hb : Burst q U V R H ε i s) :
    Scan.initial U V = i ∧ i + duration s ≤ Echo.firstLength R H ∧
    ∀ w ∈ Icc 1 (duration s), Scan.fraction (fun j => U (i+j)) (fun j => V (i+j)) w = 1 := by
  have hp : duration s ≤ Echo.firstLength R H-i := by
    rw [duration,Nat.ceil_le,Nat.cast_sub hb.later,div_le_iff₀ rate_pos,mul_comm]
    exact hb.lead.2.1.le
  have ht := hb.later
  refine ⟨first_eq hb.first,by omega,fun w hw => ?_⟩
  have hu := hw.2
  have he (j : ℕ) (hj : j ∈ Finset.range w) : U (i+j) ≠ V (i+j) :=
    hb.run.1 _ ⟨Nat.le_add_right ..,by have := Finset.mem_range.mp hj; omega⟩
  have hw' : 0 < w := hw.1
  rw [Scan.fraction,Finset.sum_congr rfl (fun j hj => if_pos (he j hj)),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_one,div_self (by positivity)]

def steps (E : Set ℝ) (l : ℝ) := {ε : ℝ | 0 < ε ∧ l+ε ∈ E}

structure Law (E : Set ℝ) (l : ℝ) (q : ℕ → ℝ) (U : ℕ → Bool) (R : ℕ → ℕ)
    (V : E → ℕ → Bool) (H : E → ℕ → ℕ) : Prop where
  locate : ∃ K > 0, ∀ ε > 0, ∀ h : l+ε ∈ E,
    let P := H ⟨l+ε,h⟩
    let j := Echo.firstLength R P
    First (fun i => R i ≠ P i) j ∧ |(trigger q ε:ℝ)-j| ≤ K
  upper : ∀ p > (1:ℝ), ∀ b : ℝ, ∀ᶠ ε in 𝓝[steps E l] 0, ∀ h : l+ε ∈ E, ∀ i,
    U i ≠ V ⟨_,h⟩ i → Cap q ε i (Echo.firstLength R (H ⟨_,h⟩)) (level p ε+b)
  lower : ∀ D, RightFull D → ∀ b : ℝ, ∀ δ > 0, ∃ᶠ i in atTop, ∃ ε ∈ D,
    ε ∈ Ioo 0 δ ∧ ∃ h : l+ε ∈ E, Burst q U (V ⟨_,h⟩) R (H ⟨_,h⟩) ε i (level 1 ε+b)

theorem law (h : Echo.Uniform E f) (hl : l ∈ E) (ha : Sharp E f l) :
    Law E l (Q (f l)) (bits (f l)) (digit (f l))
      (fun z => bits (f z)) (fun z => digit (f z)) := by
  obtain ⟨L,hL,hc⟩ := comparison h
  refine ⟨⟨slack L,slack_pos hL,fun ε hε ht =>
    ⟨(hc _ hl ε hε ht).spec.2,(hc _ hl ε hε ht).locate⟩⟩,?_,?_⟩
  · intro p hp b
    have hu := ha.amplitude (D := steps E l) h hl (fun _ he => he.1) (fun _ he => he.2) p hp b
    filter_upwards [hu] with ε hε _
    exact hε
  intro D hd b δ hδ
  apply (ha.unavoidable h hl D hd b δ hδ).mono
  rintro i ⟨ε,hε,hi,he,hb⟩
  exact ⟨ε,hε,hi,he,hb⟩

structure Joint (E : Set ℝ) (r : ℕ → ℝ) (l : ℝ) (q : ℕ → ℝ)
    (U : ℕ → Bool) (R : ℕ → ℕ) (V : E → ℕ → Bool) (H : E → ℕ → ℕ) : Prop where
  bits : Law E l q U R V H
  lengths : Resolution.Edge E l q U R V H
  criterion : Resolution.Sharp E r l q U R V H

theorem joint {r : ℕ → ℝ} (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Resolution.Scale r) :
    ∀ᵐ l ∂volume.restrict E, Joint E r l (Q (f l)) (bits (f l)) (digit (f l))
      (fun z => bits (f z)) (fun z => digit (f z)) := by
  filter_upwards [ae_restrict_mem he,sharp h he hf,Resolution.edge h he hf,
    Resolution.sharp h he hf hr] with l hl ha h₁ h₂
  exact ⟨law h hl ha,h₁,h₂⟩

open Echo (Station ApartOn Outcomes Experiments)
variable {δ d C σ c : ℝ} {u : Flux.Base} {r : ℕ → ℝ}

/-- Both laws on the same actual records, independently of the axes
and of which crossing marks each bit. -/
def Reading (p : Letter.Family δ d C σ l c u D) (E : Set ℝ) (r : ℕ → ℝ) :=
  ∀ x ∈ Data.first d, ∀ y ∈ Data.second d, ∀ v t : Particle.Velocity, v.unit → t.unit →
    ∃ (b : Logbook (u 0) C (Selection.record u l))
      (w : ∀ z : E, Logbook (u 0) C (Selection.record u z)),
      (∀ ε, Station (p.world ε).g b x v d) ∧
      (∀ z : E, Station (p.world (z-l)).g (w z) y t d ∧ ApartOn p (z-l) b (w z)) ∧
      ∀ (a : Axes b) (j : ℕ → Scan.Cut)
        (e : ∀ z : E, Axes (w z)) (k : E → ℕ → Scan.Cut),
        let X := a.signal (p.world 0).g
        let Y (z : E) := (e z).signal (p.world (z-l)).g
        (∀ ε, ∀ (a' : Axes b) (j' : ℕ → Scan.Cut),
          Scan.word (a'.signal (p.world ε).g) j' = Scan.word X j ∧
          Scan.lengths (a'.signal (p.world ε).g) j' = Scan.lengths X j) ∧
        Outcomes E l (Scan.word X j) (Scan.lengths X j)
          (fun z => Scan.word (Y z) (k z)) (fun z => Scan.lengths (Y z) (k z)) ∧
        Joint E r l (fun i => (b.continuants i).1) (Scan.word X j) (Scan.lengths X j)
          (fun z => Scan.word (Y z) (k z)) (fun z => Scan.lengths (Y z) (k z))

theorem reading {p : Letter.Family δ d C σ l c u D} (he : Experiments p E)
    (hx : Point (Selection.record u l))
    (hh : Joint E r l (Q (Selection.record u l)) (bits (Selection.record u l))
      (digit (Selection.record u l)) (fun z => bits (Selection.record u z))
        (fun z => digit (Selection.record u z))) : Reading p E r := by
  intro x hx' y hy v t hv ht
  obtain ⟨b,w,hb,hw,ho⟩ := he x hx' y hy v t hv ht
  refine ⟨b,w,hb,hw,fun a j e k => ⟨(ho a j e k).1,(ho a j e k).2,?_⟩⟩
  dsimp only
  have hu := (hb 0).scan a j
  have hv := fun z => (hw z).1.scan (e z) (k z)
  simp only [b.Q_eq hx,hu.1,hu.2,fun z => (hv z).1,fun z => (hv z).2]
  exact hh

theorem exists_streaks (hδ : 0 < δ) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ E : Set ℝ, IsCompact E ∧ 0 < volume E ∧ Echo.Thick E ∧ E ⊆ Selection.selected C σ u ∧
        Echo.Uniform E (Selection.record u) ∧
        ∀ r, Resolution.Scale r → ∀ᵐ l ∂volume.restrict E, l ∈ E ∧
          (∀ᵐ m ∂volume.restrict E, PairData (Selection.record u l) (Selection.record u m)) ∧
          ∃ D, MeasurableSet D ∧ D ⊆ Ioi 0 ∧ RightFull D ∧
            ∀ c, ∃ p : Letter.Family δ d C σ l c u D,
              p.Complete (fun j => Recurrence.power j) ∧ Reading p E r := by
  obtain ⟨d,C,h⟩ := Echo.exists_exceptions hδ
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,_,hl⟩ := h A
  refine ⟨u,σ,hu,ha,hr,E,hc,hp,ht,hs,hf,fun r h₁ => ?_⟩
  filter_upwards [hl,joint hf hc.measurableSet (Selection.measurable_record u) h₁] with l hx hj
  obtain ⟨hx,hp,D,hm,hd,hr,hw⟩ := hx
  refine ⟨hx,hp,D,hm,hd,hr,fun c => ?_⟩
  obtain ⟨p,hp,he⟩ := hw c
  exact ⟨p,hp,reading he (hf.regular.point _ (mem_image_of_mem _ hx)) hj⟩

end
end Tidal.Streak
