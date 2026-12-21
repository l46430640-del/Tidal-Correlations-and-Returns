import Tidal.Pilot.Shift
import Tidal.Pilot.Area

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
open Form
variable {ι : Type} {S : Set Plane} {J : Set ℝ} {d : System P} {α β : Plane → Plane}

def cell (P : ℝ) (i : ℤ) := {p : Plane | p 0-i • P ∈ Ico 0 P}
def wraps (P : ℝ) (S : Set Plane) := {p : Plane | ∃ i : ℤ, p+jump P i ∈ S}

theorem disjoint (hp : 0 < P) : Pairwise (Function.onFun Disjoint (cell P)) := by
  intro i j h
  apply Set.disjoint_left.mpr
  intro p hi hj
  have he := existsUnique_sub_zsmul_mem_Ico hp (p 0) 0
  rw [zero_add] at he
  exact h (he.unique hi hj)

theorem measurable (P : ℝ) (i : ℤ) : MeasurableSet (cell P i) :=
  ((show Measurable (fun x : Plane => x 0) from measurable_pi_apply 0).sub_const (i • P)) measurableSet_Ico

theorem wrap_bound (hp : 0 < P) (S : Set Plane) :
    volume (cell P 0 ∩ wraps P S) ≤ volume S := by
  let V := toMeasurable volume S
  let F (i : ℤ) := cell P i ∩ V
  have hf (i : ℤ) : MeasurableSet (F i) :=
    (measurable P i).inter (measurableSet_toMeasurable ..)
  have hd : Pairwise (Function.onFun Disjoint F) := fun i j h =>
    (disjoint hp h).mono inter_subset_left inter_subset_left
  have he : cell P 0 ∩ wraps P S ⊆ ⋃ i : ℤ, (fun p => p+jump P i) ⁻¹' F i := by
    rintro p ⟨ha,i,hi⟩
    apply mem_iUnion.mpr
    refine ⟨i,?_,subset_toMeasurable volume S hi⟩
    simpa [cell] using! ha
  apply (measure_mono he).trans
  apply (measure_iUnion_le _).trans
  simp only [measure_preimage_add_right]
  rw [← measure_iUnion hd hf]
  exact (measure_mono (show (⋃ i, F i) ⊆ V from iUnion_subset fun _ =>
    inter_subset_right)).trans_eq (measure_toMeasurable ..)

def Lift (P : ℝ) (α : Plane → Plane) :=
  Deck P α ∧ ∀ S, volume (α ⁻¹' S) ≤ volume S

theorem Lift.comp (hα : Lift P α) (hβ : Lift P β) : Lift P (α ∘ β) :=
  ⟨hα.1.comp hβ.1,fun S => (hβ.2 _).trans (hα.2 S)⟩

theorem System.lift (d : System P) (ht : A ≤ t) : Lift P (d.launch A t) := by
  refine ⟨d.deck ht,fun S => ?_⟩
  exact (measure_mono (preimage_mono (subset_toMeasurable volume S))).trans
    ((d.preimage ht (measurableSet_toMeasurable ..)).trans_eq (measure_toMeasurable ..))

theorem translate_lift (hf : Measurable f) (hl : Function.Periodic f P) :
    Lift P (translate f) :=
  ⟨translate_deck hl,(translation hf).measure_preimage_le⟩

theorem Lift.bound (h : Lift P α) (hp : 0 < P) (S : Set Plane) :
    volume (cell P 0 ∩ α ⁻¹' wraps P S) ≤ volume S := by
  have he : cell P 0 ∩ α ⁻¹' wraps P S ⊆ cell P 0 ∩ wraps P (α ⁻¹' S) := by
    rintro p ⟨ha,i,hi⟩
    exact ⟨ha,i,by rwa [mem_preimage,h.1]⟩
  exact (measure_mono he).trans ((wrap_bound hp _).trans (h.2 S))

def rectangle (J : Set ℝ) (B : ℝ) := {p : Plane | p 0 ∈ J ∧ |p 1| ≤ B}

theorem area (J : Set ℝ) (B : ℝ) :
    volume (rectangle J B) ≤ volume J * ENNReal.ofReal (2*B) := by
  have he : rectangle J B = MeasurableEquiv.finTwoArrow ⁻¹' (J ×ˢ Icc (-B) B) := by
    ext p; exact and_congr Iff.rfl abs_le
  rw [he]
  apply ((volume_preserving_finTwoArrow ℝ).measure_preimage_le _).trans_eq
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
  ring_nf

theorem Lift.loss (h : Lift P α) (hp : 0 < P) (J : Set ℝ) (B : ℝ) :
    volume (cell P 0 ∩ α ⁻¹' wraps P (rectangle J B)) ≤ volume J * ENNReal.ofReal (2*B) :=
  (h.bound hp _).trans (area ..)

/-- No regularity of the limiting map and no uniform convergence are needed. -/
theorem lift_limit {F : ℕ → Plane → Plane} (h : ∀ n, Lift P (F n))
    (ht : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (α p))) : Lift P α := by
  constructor
  · intro p i
    apply tendsto_nhds_unique (ht (p+jump P i))
    simp_rw [fun n => (h n).1 p i]
    exact (ht p).add_const _
  intro S
  by_contra! hh
  obtain ⟨U,hu,ho,he⟩ := S.exists_isOpen_lt_of_lt _ hh
  let V (n : ℕ) := {p : Plane | ∀ j ≥ n, F j p ∈ U}
  have hm : Monotone V := fun _ _ hab _ hp j hj => hp j (hab.trans hj)
  have hs : α ⁻¹' S ⊆ ⋃ n, V n := by
    intro p hp
    exact mem_iUnion.mpr (eventually_atTop.mp ((ht p).eventually (ho.mem_nhds (hu hp))))
  apply he.not_ge
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show V n ⊆ F n ⁻¹' U from fun _ hp =>
    hp n le_rfl)).trans ((h n).2 U)

end
end Tidal.Pilot
