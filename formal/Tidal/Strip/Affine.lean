import Tidal.Disk.Entries

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Affine dependence on the spatial derivative of the unknown. -/
def LinearJet (f : (ι → ℂ) → E) : Prop :=
  ∃ B : (ι → ℂ) →L[ℂ] E, ∀ v, f v = f 0 + B v

namespace LinearJet
section
omit [Fintype ι]
variable {f g : (ι → ℂ) → E}

theorem const (c : E) : LinearJet (fun _ : ι → ℂ => c) :=
  ⟨0,fun _ => (add_zero _).symm⟩

theorem proj (j : ι) : LinearJet (fun v : ι → ℂ => v j) :=
  ⟨ContinuousLinearMap.proj j,fun _ => (zero_add _).symm⟩

theorem add (hf : LinearJet f) (hg : LinearJet g) : LinearJet (fun v => f v + g v) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B+C,fun v => ?_⟩
  dsimp only
  rw [hB v,hC v,add_apply]
  abel

theorem sub (hf : LinearJet f) (hg : LinearJet g) : LinearJet (fun v => f v - g v) := by
  obtain ⟨B,hB⟩ := hf
  obtain ⟨C,hC⟩ := hg
  refine ⟨B-C,fun v => ?_⟩
  dsimp only
  rw [hB v,hC v,sub_apply]
  abel

theorem smul (hf : LinearJet f) (c : ℂ) : LinearJet (fun v => c • f v) := by
  obtain ⟨B,hB⟩ := hf
  exact ⟨c • B,fun v => by dsimp only; rw [hB v,smul_add,smul_apply]⟩

theorem left {f : (ι → ℂ) → ℂ} (hf : LinearJet f) (c : ℂ) :
    LinearJet (fun v => c * f v) := hf.smul c

theorem right {f : (ι → ℂ) → ℂ} (hf : LinearJet f) (c : ℂ) :
    LinearJet (fun v => f v * c) := by simpa only [mul_comm c] using hf.left c

theorem div {f : (ι → ℂ) → ℂ} (hf : LinearJet f) (c : ℂ) :
    LinearJet (fun v => f v / c) := by simpa only [div_eq_mul_inv] using hf.right c⁻¹

end

theorem vector {f : (ι → ℂ) → ι → ℂ} (h : ∀ j, LinearJet (fun v => f v j)) :
    LinearJet f := by
  choose B hB using h
  exact ⟨ContinuousLinearMap.pi B, fun v => funext fun j => hB j v⟩

end LinearJet

variable [DecidableEq ι]

def row (j : ι) := ContinuousLinearMap.smulRightL ℂ (ι → ℂ) E
  (ContinuousLinearMap.proj j)

def linearPart (f : (ι → ℂ) → E) : (ι → ℂ) →L[ℂ] E :=
  ∑ j, row j (f (Pi.single j 1) - f 0)

theorem LinearJet.evaluate {f : (ι → ℂ) → E} (hf : LinearJet f) (v : ι → ℂ) :
    f v = f 0 + linearPart f v := by
  obtain ⟨B,hB⟩ := hf
  have he : v = ∑ j, v j • Pi.single j (1:ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hB v]
  congr 1
  conv_lhs => rw [he,map_sum]
  unfold linearPart
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,hB (Pi.single j 1),add_sub_cancel_left]
  rfl

theorem LinearJet.column {f : (ι → ℂ) → E} (hf : LinearJet f) (j : ι) :
    linearPart f (Pi.single j 1) = f (Pi.single j 1) - f 0 := by
  conv_rhs => lhs; rw [hf.evaluate]
  rw [add_sub_cancel_left]

end
end Tidal.Strip
