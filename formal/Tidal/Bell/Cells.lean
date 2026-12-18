import Tidal.Bell.Before
import Tidal.Grid.Cylinder

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {S : Set ℝ} {f : ℝ → ℝ} {K : ℝ} {ι : Type} [Nonempty ι] [Countable ι]

/-- Refine a countable measurable cover by closed pieces up to a null set. -/
theorem refine_cells (hf : Fiber S f K) (E : ι → Set ℝ) (hm : ∀ i, MeasurableSet (E i))
    (hs : ∀ i, E i ⊆ S) (he : ∀ᵐ x ∂volume.restrict S, ∃ i, x ∈ E i) :
    ∃ (W : ℕ → Set ℝ) (q : ℕ → ι), (∀ j, IsClosed (W j) ∧ W j ⊆ E (q j)) ∧
      ∀ᵐ x ∂volume.restrict S, ∃ j, x ∈ W j := by
  have ht : volume S < ⊤ := by
    have h := hf.domination univ
    rw [Measure.map_apply_of_aemeasurable hf.map MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  choose V hV hc hv using fun i (n : ℕ) => (hm i).exists_isCompact_sdiff_lt
    (((measure_mono (hs i)).trans_lt ht).ne) (ENNReal.ofReal_pos.mpr (exp_pos (-1*n))).ne'
  obtain ⟨q,hq⟩ := exists_surjective_nat (ι × ℕ)
  refine ⟨fun j => V (q j).1 (q j).2,fun j => (q j).1,
    fun j => ⟨(hc _ _).isClosed,hV _ _⟩,?_⟩
  have ha (i : ι) : ∀ᵐ x ∂volume.restrict S, ∀ᶠ n in atTop, x ∉ E i \ V i n :=
    bc (exp_summable one_pos) (.of_forall fun n =>
      (Measure.restrict_le_self _).trans (hv i n).le)
  filter_upwards [he,ae_all_iff.mpr ha] with x hx hy
  obtain ⟨i,hi⟩ := hx
  obtain ⟨n,hn⟩ := (hy i).exists
  obtain ⟨j,hj⟩ := hq (i,n)
  exact ⟨j,by simpa only [hj] using (show x ∈ V i n from Classical.byContradiction fun h => hn ⟨hi,h⟩)⟩

def accepts (f : ℝ → ℝ) (T : Set ℝ) {n : ℕ} (L : Fin n → ℕ) :=
  ∃ x ∈ T, ∀ i, L i = digit (f x) i

def learn (f : ℝ → ℝ) (W : ℕ → Set ℝ) {n : ℕ} (L : Fin n → ℕ) :=
  if h : ∃ j, accepts f (W j) L then Nat.find h else 0

private theorem rejected (hf : Fiber S f K) {W : Set ℝ} (hs : W ⊆ S) (hc : IsClosed W)
    {x : ℝ} (hx : x ∈ S) (hw : x ∉ W) :
    ∀ᶠ n in atTop, ¬accepts f W (fun i : Fin n => digit (f x) i) := by
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp hc.isOpen_compl x hw
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hr] with n hn
  rintro ⟨y,hy,he⟩
  have ha : Agree n (f x) (f y) :=
    fun i hi => Subtype.ext (congrArg (max 1) (he ⟨i,hi⟩))
  have hd := (Watch.diameter (hf.image x hx) (hf.image y (hs hy)) ha).trans (Grid.decay ..)
  have hb := (hf.lower x hx y (hs hy)).trans (mul_le_mul_of_nonneg_left hd hf.constant)
  exact hu (show y ∈ Metric.ball x r by
    rw [Metric.mem_ball,dist_comm,Real.dist_eq]
    exact hb.trans_lt hn) hy

/-- The least compatible closed piece stabilizes at the first one
containing the true base. Its index also works at almost all nearby changes. -/
theorem learnt (hf : Fiber S f K) {W : ℕ → Set ℝ} (hc : ∀ j, IsClosed (W j))
    (hs : ∀ j, W j ⊆ S) (he : ∀ᵐ x ∂volume.restrict S, ∃ j, x ∈ W j) :
    ∀ᵐ x ∂volume.restrict S, ∃ j, x ∈ W j ∧
      (∃ D : Set ℝ, RightFull D ∧ ∀ ε ∈ D, x+ε ∈ W j) ∧
      ∀ᶠ n in atTop, learn f W (fun i : Fin n => digit (f x) i) = j := by
  have h (j) := (ae_restrict_iff' (hc j).measurableSet).mp
    (right_fibres (hc j).measurableSet (P := fun _ _ => True)
      (.of_forall fun _ => .of_forall fun _ => trivial))
  filter_upwards [he,ae_restrict_of_ae (ae_all_iff.mpr h)] with x hx hr
  let j := Nat.find hx
  have hj : x ∈ W j := Nat.find_spec hx
  obtain ⟨_,D,_,_,hd,hD⟩ := hr _ hj
  refine ⟨j,hj,⟨D,hd,fun ε hε => (hD ε hε).1⟩,?_⟩
  filter_upwards [(eventually_all_finite (finite_Iio j)).mpr (fun i hi =>
    rejected hf (hs i) (hc i) (hs j hj) (Nat.find_min hx hi))] with n hn
  have hv : ∃ i, accepts f (W i) (fun t : Fin n => digit (f x) t) :=
    ⟨j,x,hj,fun _ => rfl⟩
  rw [learn,dif_pos hv]
  exact le_antisymm (Nat.find_min' hv ⟨x,hj,fun _ => rfl⟩)
    (not_lt.mp fun hi => hn _ hi (Nat.find_spec hv))

end
end Tidal.Bell
