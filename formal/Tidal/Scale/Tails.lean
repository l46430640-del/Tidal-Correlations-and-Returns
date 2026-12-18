import Tidal.Scale.Supply
import Tidal.Fan.Choices
import Tidal.Echo.Twins

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)

variable {A σ l δ x z : ℝ} {E H : Set ℝ} {f : ℝ → ℝ} {p : List ℕ} {n : ℕ}

/-- The lost tails after appending a fixed block to a long prefix. -/
def missed (f : ℝ → ℝ) (l σ δ : ℝ) (H : Set ℝ) (n : ℕ) (p : List ℕ) :=
  {z ∈ Ioo (0:ℝ) 1 | 0 < Streak.side σ n * (gaussWord p z - gaussMap^[n] (f l)) ∧
    ¬Reached f l δ H (branch (f l) n (gaussWord p z))}

theorem Supply.missed_lt (h : Supply A σ l E H f) (hδ : 0 < δ)
    (hp : Echo.Legal p) {c : ℝ≥0∞} (hc : 0 < c) :
    ∀ᶠ n in atTop, volume (missed f l σ δ H n p) < c := by
  let d := 1/2 * (1/2*volume (gaussCylinder p)*c)
  have hd : 0 < d := by
    have hu : (1/2:ℝ≥0∞) ≠ 0 := by norm_num
    exact ENNReal.mul_pos hu (mul_ne_zero (mul_ne_zero hu (Echo.cylinder_positive hp).ne') hc.ne')
  filter_upwards [(Fan.shrink (f l)).eventually (h.interval hδ hd)] with n he
  obtain ⟨B,hm,hb,ha⟩ := he
  let w := (word (f l) n).val
  have hw : Echo.Legal w := (word _ _).property.2
  let U := Ioo (0:ℝ) 1 ∩ Echo.graft w p ⁻¹' B
  have hu : MeasurableSet U :=
    measurableSet_Ioo.inter ((Echo.graft_meas w p).measurable hm)
  have hs : missed f l σ δ H n p ⊆ U := by
    rintro z ⟨hz,hz',hn⟩
    refine ⟨hz,of_not_not fun hB => hn (ha _ ?_ hB)⟩
    exact Fan.to_target h.point h.chart.1 (gaussWord_mem_open_unit p hp hz) hz'
  have ht : gaussWord p '' U ⊆ Ioo (0:ℝ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact gaussWord_mem_open_unit p hp hz.1
  have h₁ := gaussWord_image_measure_ge p hp hu inter_subset_left
  have h₂ := gaussWord_image_measure_ge w hw
    ((measurableEmbedding_gaussWord p).measurableSet_image' hu) ht
  have h₃ : gaussWord w '' (gaussWord p '' U) ⊆ B := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact hz.2
  by_contra! hle
  apply hb.not_ge
  rw [← Entropy.length,show cyl (f l) n = gaussCylinder w from rfl]
  refine le_trans ?_ (h₂.trans (measure_mono h₃))
  rw [show d * volume (gaussCylinder w) = 1/2 * volume (gaussCylinder w) *
    (1/2 * volume (gaussCylinder p) * c) by unfold d; ring]
  exact mul_le_mul_right ((mul_le_mul_right (hle.trans (measure_mono hs)) _).trans h₁) _

/-- A finite menu of continuations can be realized with the very same
future. The excluded set of common tails has outer measure tending to zero. -/
theorem Supply.common (h : Supply A σ l E H f) (hδ : 0 < δ)
    {P : Finset (List ℕ)} (hp : ∀ p ∈ P, Echo.Legal p) {c : ℝ≥0∞} (hc : 0 < c) :
    ∀ᶠ n in atTop, volume (⋃ p ∈ P, missed f l σ δ H n p) < c := by
  induction P using Finset.induction_on generalizing c with
  | empty => exact .of_forall fun n => by simpa using hc
  | @insert p P _ ih =>
    obtain ⟨h₁,h₂⟩ := (Finset.forall_mem_insert _ _ _).mp hp
    have hr := ENNReal.half_pos hc.ne'
    filter_upwards [h.missed_lt hδ h₁ hr,ih h₂ hr] with n he ht
    rw [Finset.set_biUnion_insert]
    exact (measure_union_le _ _).trans_lt ((ENNReal.add_lt_add he ht).trans_eq
      (ENNReal.add_halves _))

def Available (f : ℝ → ℝ) (l σ δ : ℝ) (H : Set ℝ) (n : ℕ) (P : Finset (List ℕ)) :=
  ∃ z ∈ Ioo (0:ℝ) 1, ∀ p ∈ P,
    0 < Streak.side σ n * (gaussWord p z - gaussMap^[n] (f l)) →
      Reached f l δ H (branch (f l) n (gaussWord p z))

theorem Supply.available (h : Supply A σ l E H f) (hδ : 0 < δ)
    {P : Finset (List ℕ)} (hp : ∀ p ∈ P, Echo.Legal p) :
    ∀ᶠ n in atTop, Available f l σ δ H n P := by
  filter_upwards [h.common hδ hp zero_lt_one] with n hn
  have ht : ¬ Ioo (0:ℝ) 1 ⊆ ⋃ p ∈ P, missed f l σ δ H n p := by
    intro hs
    have hm := (measure_mono hs).trans_lt hn
    simp at hm
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp ht
  refine ⟨z,hz,fun p hp hd => ?_⟩
  by_contra he
  exact hz' (mem_iUnion₂.mpr ⟨p,hp,hz,hd,he⟩)

end
end Tidal.Scale
