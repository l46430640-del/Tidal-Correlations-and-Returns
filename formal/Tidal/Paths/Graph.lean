import Tidal.Paths.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

structure Graph (s : Model) (A B M : ℝ) (x τ : ℝ → ℝ) : Prop where
  pos : 0 < M
  slope : ∀ i ∈ Icc A B, ∀ j ∈ Icc A B,
    dist (x i) (x j) ≤ M*dist i j ∧ dist (τ i) (τ j) ≤ M*dist i j
  secant : ∀ i ∈ Icc A B, ∀ j ∈ Icc A B, i < j → ∀ C N : ℝ,
    (∀ t ∈ Icc i j, speed s (t,x t) ≤ C ∧ s.N (t,x t) ≤ N) →
      ((x j-x i)/C)^2 + ((τ j-τ i)/N)^2 ≤ (j-i)^2

variable {s : Model}

theorem Past.graph (h : Past s a b T x τ) :
    ∃ (M : ℝ) (y σ : ℝ → ℝ), Graph s (T a) (T b) M y σ ∧
      ∀ t ∈ Icc a b, y (T t) = x t ∧ σ (T t) = τ t := by
  obtain ⟨M,hm⟩ := h.bounds
  have hc := h.time.continuousOn
  rw [uIcc_of_le h.order] at hc
  have hr := intermediate_value_Icc h.order hc
  have hi (r) (hu : r ∈ Icc (T a) (T b)) : ∃ t ∈ Icc a b, T t = r := hr hu
  choose! f hf he using hi
  have hu (t) (ht : t ∈ Icc a b) : T t ∈ Icc (T a) (T b) :=
    ⟨h.mono (left_mem_Icc.mpr h.order) ht ht.1,h.mono ht (right_mem_Icc.mpr h.order) ht.2⟩
  have hl (t) (ht : t ∈ Icc a b) := h.same (hf _ (hu t ht)) ht (he _ (hu t ht))
  refine ⟨M,x ∘ f,τ ∘ f,⟨hm.1,?_,?_⟩,hl⟩
  · intro i hi j hj
    have hv := h.distance hm (hf i hi) (hf j hj)
    rwa [he i hi,he j hj] at hv
  intro i hi j hj hij C N hv
  have ho : f i ≤ f j := by
    by_contra! hg
    have hn := h.mono (hf j hj) (hf i hi) hg.le
    rw [he i hi,he j hj] at hn
    exact hij.not_ge hn
  have hb (t) (ht : t ∈ Icc (f i) (f j)) : speed s (T t,x t) ≤ C ∧ s.N (T t,x t) ≤ N := by
    have hg := Icc_subset_Icc (hf _ hi).1 (hf _ hj).2 ht
    have ht' : T t ∈ Icc i j :=
      ⟨(he i hi).symm.trans_le (h.mono (hf i hi) hg ht.1),
        (h.mono hg (hf j hj) ht.2).trans_eq (he j hj)⟩
    rw [← (hl t hg).1]
    exact hv _ ht'
  have hd := h.secant (hf _ hi).1 (hf _ hj).2 ho hb
  rwa [he i hi,he j hj] at hd

theorem Graph.cont (h : Graph s A B M x τ) :
    ContinuousOn x (Icc A B) ∧ ContinuousOn τ (Icc A B) := by
  have he : LipschitzOnWith ⟨M,h.pos.le⟩ x (Icc A B) :=
    LipschitzOnWith.of_dist_le_mul fun i hi j hj => (h.slope i hi j hj).1
  have hf : LipschitzOnWith ⟨M,h.pos.le⟩ τ (Icc A B) :=
    LipschitzOnWith.of_dist_le_mul fun i hi j hj => (h.slope i hi j hj).2
  exact ⟨he.continuousOn,hf.continuousOn⟩

end
end Tidal.Paths
