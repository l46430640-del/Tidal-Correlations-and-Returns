import Tidal.Smooth.Joint
import Tidal.Strip.Mixed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Disk Jets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {a : ℝ} {n : ℕ}
  {U : Set X} {f g : ℝ → X → ℂ}

/-- Joint continuity and spatial analyticity on a fixed cylinder. -/
structure Slice (a : ℝ) (U : Set X) (f : ℝ → X → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry f) (Ici a ×ˢ U)
  diff : ∀ t ∈ Ici a, ∀ x ∈ U, DifferentiableAt ℂ (f t) x

def Rate (a : ℝ) (U : Set X) (f g : ℝ → X → ℂ) :=
  ∀ t ∈ Ici a, ∀ x ∈ U, HasDerivWithinAt (fun r => f r x) (g t x) (Ici a) t

/-- All time derivatives up to the given order are holomorphic on
the very same spatial domain. -/
def Level (a : ℝ) (U : Set X) : ℕ → (ℝ → X → ℂ) → Prop
  | 0, f => Slice a U f
  | n+1, f => Slice a U f ∧ ∃ g, Rate a U f g ∧ Level a U n g

theorem Slice.spatial [FiniteDimensional ℂ X] (h : Slice a U f) (ho : IsOpen U) (e : X) :
    Slice a U (fun t => D e (f t)) := by
  have he : (Ici a ×ˢ (univ : Set X)) ∩ (univ ×ˢ U) = Ici a ×ˢ U := by
    ext; simp
  have hc := continuous_fderiv (u := f) (S := Ici a) isClosed_Ici (isOpen_univ.prod ho)
    (by rw [he]; exact h.cont) (fun _ ht _ hx => h.diff _ ht _ hx.2)
  rw [he] at hc
  exact ⟨hc.clm_apply continuousOn_const,fun t ht _ hx => variation _ ho (h.diff t ht) hx⟩

namespace Level

theorem base (h : Level a U n f) : Slice a U f := by
  cases n <;> simp only [Level] at h
  · exact h
  · exact h.1

theorem step (h : Level a U (n+1) f) : ∃ g, Rate a U f g ∧ Level a U n g := by
  rw [Level] at h
  exact h.2

theorem create (hf : Slice a U f) (ht : Rate a U f g) (hg : Level a U n g) :
    Level a U (n+1) f := by
  rw [Level]
  exact ⟨hf,g,ht,hg⟩

theorem lower (h : Level a U (n+1) f) : Level a U n f := by
  induction n generalizing f with
  | zero => rw [Level]; exact h.base
  | succ n ih =>
    obtain ⟨g,ht,hg⟩ := h.step
    exact create h.base ht (ih hg)

theorem spatial [FiniteDimensional ℂ X] (h : Level a U n f) (ho : IsOpen U) (e : X) :
    Level a U n (fun t => D e (f t)) := by
  have h₀ := h.base.spatial ho e
  induction n generalizing f with
  | zero => rw [Level]; exact h₀
  | succ n ih =>
    obtain ⟨g,ht,hg⟩ := h.step
    have hd := hg.base.spatial ho e
    refine create h₀ ?_ (ih hg hd)
    intro t ht' x hx
    exact Strip.mixed (Segment.ray a) ho ht' hx (h.base.diff a self_mem_Ici x hx)
      hg.base.cont hg.base.diff
      (hd.cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hr => ⟨hr,hx⟩)) ht

end Level

end
end Tidal.Smooth
