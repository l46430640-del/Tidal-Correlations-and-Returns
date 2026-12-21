import Tidal.Paths.Chord

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

def antideriv (A B : ℝ) (f : ℝ → ℝ) := Frame.primitive A (fun t => f (min t B))

def average (A B δ : ℝ) (f : ℝ → ℝ) (i : ℝ) :=
  (antideriv A B f (i+δ) - antideriv A B f i)/δ

theorem diff (hf : ContinuousOn f (Icc A B)) (hi : i ∈ Icc A B) :
    HasDerivAt (antideriv A B f) (f i) i := by
  have he : ContinuousOn (fun t => f (min t B)) (Ici A) :=
    hf.comp (continuous_id.min continuous_const).continuousOn fun t ht =>
      ⟨le_min ht (hi.1.trans hi.2),min_le_right ..⟩
  exact (primitive_deriv he hi.1).congr_deriv (congrArg f (min_eq_left hi.2))

theorem slope (hf : ContinuousOn f (Icc A B)) (hd : 0 ≤ δ)
    (hi : A ≤ i) (hj : i+δ ≤ B) :
    HasDerivAt (average A B δ f) ((f (i+δ)-f i)/δ) i := by
  have hu := le_add_of_nonneg_right (a := i) hd
  exact (((diff hf ⟨hi.trans hu,hj⟩).comp_add_const i δ).sub
    (diff hf ⟨hi,hu.trans hj⟩)).div_const δ

theorem sample (hf : ContinuousOn f (Icc A B)) (hd : 0 < δ)
    (hi : A ≤ i) (hj : i+δ ≤ B) :
    ∃ t ∈ Icc i (i+δ), average A B δ f i = f t := by
  have hu (t) (ht : t ∈ Icc i (i+δ)) := diff hf (Icc_subset_Icc hi hj ht)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (antideriv A B f) f
    (lt_add_of_pos_right i hd) (fun t h => (hu t h).continuousAt.continuousWithinAt)
    (fun t h => hu t (Ioo_subset_Icc_self h))
  rw [add_sub_cancel_left] at he
  exact ⟨t,Ioo_subset_Icc_self ht,he.symm⟩

end
end Tidal.Paths
