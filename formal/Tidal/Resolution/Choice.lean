import Tidal.Resolution.Silent
import Tidal.Echo.Flexible

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal
open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

variable {E : Set ℝ} {f : ℝ → ℝ} {K D : ℝ} {r : ℕ → ℝ}

def ahead (E : Set ℝ) (f : ℝ → ℝ) (n i j : ℕ) (x : ℝ) :=
  ∃ y ∈ E, x < y ∧ ∃ w : List ℕ, w.length = n ∧ Legal w ∧
    ∃ u ∈ Ioo (0:ℝ) 1, f x = graft w [i] u ∧ f y = graft w [j] u

theorem measurable_ahead (h : MeasurableSet E) (hf : Measurable f) (hi : InjOn f E)
    (n i j : ℕ) : MeasurableSet {x | ahead E f n i j x} := by
  exact Echo.paired_meas h hf hi [i] [j] (fun w => w.length = n)

def Jump (E : Set ℝ) (f : ℝ → ℝ) (r : ℕ → ℝ) (D x : ℝ) (n : ℕ) :=
  ∃ d : ℕ, 3 ≤ d ∧ D/r n < d ∧
    (ahead E f n d (d+1) x ∨ ahead E f n (d+1) d x)

theorem jump_meas (h : MeasurableSet E) (hf : Measurable f) (hi : InjOn f E)
    (r : ℕ → ℝ) (D : ℝ) (n : ℕ) : MeasurableSet {x | Jump E f r D x n} := by
  simp only [Jump,ofPred_exists,ofPred_and,ofPred_or]
  exact MeasurableSet.iUnion fun _ => (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurable_ahead h hf hi ..).union (measurable_ahead h hf hi ..)))

theorem recur (h : Fiber E f K) (hf : Measurable f) (hr : Scale r)
    (hs : ¬Summable r) (hd : 0 < D) :
    ∀ᵐ z ∂phase, ∀ x ∈ E, f x = z → ∃ᶠ n in atTop, Jump E f r D x n := by
  have hi : InjOn f E := by
    intro x hx y hy he
    simpa [he,sub_eq_zero] using h.lower x hx y hy
  suffices ht : ∀ N : ℕ, ∀ᵐ z ∂phase, ∀ x ∈ E, f x = z → ∃ n ≥ N, Jump E f r D x n by
    filter_upwards [ae_all_iff.mpr ht] with z hz x hx he
    exact frequently_atTop.mpr fun N => hz N x hx he
  intro N
  let B := E \ ⋃ n ≥ N, {x | Jump E f r D x n}
  have hm : MeasurableSet B := h.domain.diff (MeasurableSet.iUnion fun i =>
    MeasurableSet.iUnion fun _ => jump_meas h.domain hf hi ..)
  have hh : volume (f '' B) = 0 := by
    by_contra ht
    have he : f '' B ⊆ Ioo (0:ℝ) 1 := by
      rintro _ ⟨x,hx,rfl⟩
      exact (h.image _ hx.1).1
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,n,hn,d,h₁,h₂,h₃⟩ :=
      pair (hm.image_of_measurable_injOn hf (hi.mono sdiff_subset)) he
        (pos_of_ne_zero ht) hr hs hd N
    rcases (ne_of_apply_ne f (h₃.silent h₁).distinct).lt_or_gt with hh|hh
    · exact hx.2 (mem_iUnion₂.mpr ⟨n,hn,d,h₁,h₂,.inl ⟨y,hy.1,hh,h₃⟩⟩)
    obtain ⟨w,hw,hl,z,hz,hx',hy'⟩ := h₃
    exact hy.2 (mem_iUnion₂.mpr ⟨n,hn,d,h₁,h₂,.inr ⟨x,hx.1,hh,w,hw,hl,z,hz,hy',hx'⟩⟩)
  have ha : ∀ᵐ z ∂phase, z ∉ f '' B :=
    ae_restrict_of_ae (by simpa only [ae_iff,not_not,ofPred_mem_eq] using hh)
  filter_upwards [ha] with z hz x hx he
  by_contra ht
  refine hz ⟨x,⟨hx,fun hb => ht ?_⟩,he⟩
  obtain ⟨n,hn,hh⟩ := mem_iUnion₂.mp hb
  exact ⟨n,hn,hh⟩

end
end Tidal.Resolution
