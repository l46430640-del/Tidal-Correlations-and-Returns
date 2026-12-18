import Tidal.Alternation.Record
import Tidal.Assembly.Records
import Tidal.Sampling.Assembly

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

variable {δ : ℝ} {w : ℕ → ℕ → ℝ}

theorem exists_assembly_for (hδ : 0 < δ) (hw : ∀ n i, w n i ∈ Icc (0:ℝ) 1) :
    ∃ d C, ∀ A, ∃ u σ, A ≤ u 0 ∧ Data.Arcs δ d ∧ Ready (u 0) C d ∧
      ∃ S : Set ℝ, MeasurableSet S ∧ (∃ K ⊆ S, IsCompact K ∧ 0 < volume K) ∧
        S ⊆ Selection.selected C σ u ∧ volume S = volume (Selection.selected C σ u) ∧
        ∃ N : Assembly δ d C σ u S, N.Aligned w ∧ N.Samples ∧
           ∀ l : S, Alternation.Record (bits (Selection.record u l)) := by
  -- Reserve room to trace every velocity at an arc centre back to launch.
  obtain ⟨d,C,h⟩ := tidal_advance_for (lt_min hδ (by norm_num : (0:ℝ) < 1/2)) hw
    ((protected_ae.and (schedules hw)).and
      (Sampling.usual.and (Measure.quasiMeasurePreserving_fst.ae Alternation.typical)))
  refine ⟨d,C,fun A => ?_⟩
  obtain ⟨u,σ,hu,ha,hr,S,hm,hk,hs,hv,hl⟩ := h A
  have harcs : Data.Arcs δ d :=
    ⟨ha.pos,ha.short,ha.gap.trans_le (mul_le_mul_of_nonneg_right (min_le_left ..) pi_pos.le)⟩
  have hw' : d < π/4 := by
    linarith only [ha.gap.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) pi_pos.le)]
  refine ⟨u,σ,hu,harcs,hr,S,hm,hk,hs,hv,?_⟩
  choose D hD hd hf he hP using fun l : S => hl l l.2
  choose P hp using fun (c : ℝ) (l : S) => hP l c
  have stays (l : S) (ε : ℝ) : l.val + step (D l) ε ∈ S := by
    unfold step
    split
    · exact (he l ε ‹_›).1
    simp
  let r (l : S) (ε : ℝ) : S := ⟨_,stays l ε⟩
  have zero (l : S) : r l 0 = l := by apply Subtype.ext; simp [r,step]
  -- One radial history for each expansion, even when that rate occurs on
  -- the other arm of a different experiment.
  let f (l : S) := (P 0 l).f 0
  have hb (l : S) : realize C d u l (f l) := (P 0 l).experiment.base
  choose L hL using fun (l : S) (x : Rider (Data.first d)) =>
    (hb l).2 x.x (Or.inl x.inside) x.v x.unit
  choose R hR using fun (l : S) (y : Rider (Data.second d)) =>
    (hb l).2 y.x (Or.inr y.inside) y.v y.unit
  let p (c : ℝ) (l : S) : Family δ d C σ l c u (D l) :=
    let t := (P c l).setup
    ⟨⟨⟨⟨harcs,t.positive,t.family,t.small⟩,t.accurate⟩,t.stable⟩,
      (P c l).selection,(P c l).world,fun ε => f (r l ε),
      fun ε => hb (r l ε),(P c l).separated⟩
  have patterns (l : S) : Alternation.Record (bits (Selection.record u l)) := by
    obtain ⟨ε,hε,_⟩ := (p 0 l).selection.law.exists
    exact (he l ε hε).2.2.2
  refine ⟨⟨L,R,D,stays,p⟩,⟨fun l => ⟨hD l,hd l,hf l⟩,?_,hr,hw',hw,fun l ε hε =>
    (he l ε hε).2.1,?_,fun _ l ε y => hR (r l ε) y⟩,fun l ε hε => (he l ε hε).2.2.1,patterns⟩
  · intro c l
    have hc : (p c l).Census w :=
      ⟨(p c l).result hw (fun ε hε => (he l ε hε).2.1.2),(p c l).geometry,(hp c l).rates⟩
    exact hc.complete hr fun ε hε => (he l ε hε).2.1.1
  intro c l x
  change (L l x).a = f (r l 0) ∧ _
  rw [zero]
  exact hL l x

end
end Tidal.Letter
