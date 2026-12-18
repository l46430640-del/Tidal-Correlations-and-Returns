import Tidal.Bell.Initial

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open Bell
open scoped Classical

variable {A x δ d C σ ε : ℝ} {u : Flux.Base} {S : Set ℝ}
  {N : Assembly δ d C σ u S} {v : ℕ → ℕ → ℝ} {l : S}
  {R J : ℕ} {p : ℕ → ℝ}

def opening (b : Logbook A C x) (R : ℕ) (p : ℕ → ℝ) (J : ℕ) : Starts R p J :=
  ⟨captions b R p J,fun i => ⟨b.reading i,(Ranks.decoded (b.record.bit i).2.2).1,rfl⟩⟩

theorem opening_eq {b : Logbook A C x} {g : Weaver.Metric} {f : Axes b}
    {i : ℕ → Scan.Cut} {y r : ℝ}
    (ha : Actual g b) (hr : Readings g f)
    (h : Tracked A C r y (f.signal g) i) :
    h.start R p J = opening b R p J := by
  apply Subtype.ext
  funext a
  have he : Scan.phase (f.signal g) a = b.reading a := by
    rw [Scan.phase,hr.stamps,Logbook.stamp]
    exact congrArg Ranks.decode (ha.real_axis f (b.bit_pos a).le).1
  simp only [Tracked.start,film,opening,captions,he]

def Aligned.beam (h : N.Aligned v) (t : Rider (Data.second d)) :
    Beam u C S t.x t.v where
  book l := N.east l t
  launch l := by
    rw [(h.original 0 l t).1]
    exact (N.model 0 l).experiment.base.1
  angle l := by
    have ht := (h.there 0 l 0 t).2.1
    rwa [rate_zero] at ht
  velocity l := by
    have ht := (h.there 0 l 0 t).2.2
    rwa [rate_zero] at ht

/-- At a prescribed launch, even the very first displays repeat
on a set of increments of right density one. -/
theorem Aligned.still (h : N.Aligned v) (hm : MeasurableSet S) (t : Rider (Data.second d))
    (R : ℕ) (p : ℕ → ℝ) (J : ℕ) :
    ∃ D : ℝ → Set ℝ, (∀ l, RightFull (D l)) ∧
      ∀ᵐ l ∂volume.restrict S, ∀ hl : l ∈ S, let a : S := ⟨l,hl⟩
        ∀ ε ∈ D l, ε ∈ N.changes a →
          opening (N.series a t ε) R p J = opening (N.east a t) R p J := by
  let T (l : ℝ) := {ε | ∀ h : l ∈ S, let a : S := ⟨l,h⟩
    ε ∈ N.changes a → opening (N.series a t ε) R p J = opening (N.east a t) R p J}
  have hh : ∀ᵐ l ∂volume.restrict S, ∃ D : Set ℝ, RightFull D ∧ D ⊆ T l := by
    filter_upwards [(h.beam t).initial hm R p J] with l hl
    obtain ⟨he,D,hd,hD⟩ := hl
    exact ⟨D,hd,fun ε hε hl hs => Subtype.ext (hD ε hε _ (N.rate_mem hs))⟩
  let P (l : ℝ) (D : Set ℝ) := RightFull D ∧ D ⊆ T l
  let V (l : ℝ) := if ht : ∃ D, P l D then ht.choose else univ
  refine ⟨V,fun l => ?_,?_⟩
  · unfold V
    split
    · exact (by assumption : ∃ D, P l D).choose_spec.1
    simp [RightFull]
  filter_upwards [hh] with l hl h
  dsimp only
  intro ε hε hs
  rw [show V l = hl.choose from dif_pos hl] at hε
  exact hl.choose_spec.2 hε h hs

end
end Tidal.Letter.Assembly
