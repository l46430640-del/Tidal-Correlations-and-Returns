import Tidal.Strip.Affine

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Disk
variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Fintype ι]
  {S : Set ℝ} {t r : ℝ} {e x : X} {R : Submodule ℝ X}
  {F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ} {L : ℝ → X → ι → ℂ}
  {ε : ℝ → ℝ} {u : ℝ → X → ι → ℂ}

def realVec (ι : Type*) : Submodule ℝ (ι → ℂ) where
  carrier := {u | IsReal u}
  zero_mem' := IsReal.zero
  add_mem' := fun hx hy => IsReal.add hx hy
  smul_mem' := fun a _ h => IsReal.smul h a

omit [Fintype ι] in
def probe [DecidableEq ι] : Option ι → ι → ℂ
  | none => 0
  | some j => Pi.single j 1

variable [DecidableEq ι]

omit [Fintype ι] in
theorem probe_real (j : Option ι) : IsReal (probe j) := by
  cases j with
  | none => exact IsReal.zero
  | some j =>
    intro i
    simp only [probe,Pi.single_apply]
    split <;> rfl

omit [Fintype ι] in
theorem single_real (j : ι) : IsReal (Pi.single j 1) := probe_real (some j)

def constantPart (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ) (t : ℝ)
    (x : X) (u : ι → ℂ) := F t (x,u) 0

def derivativePart (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ) (t : ℝ)
    (x : X) (u : ι → ℂ) := linearPart (F t (x,u))

/-- Only the zero vector and the real coordinate vectors need to be
tested for bounds and joint regularity. -/
structure Tests (S : Set ℝ) (R : Submodule ℝ X)
    (F : ℝ → X × (ι → ℂ) → (ι → ℂ) → ι → ℂ) (ε : ℝ → ℝ) : Prop where
  affine : ∀ t ∈ S, ∀ z ∈ ball 0 1, LinearJet (F t z)
  hol : ∀ j, Hol S (fun t x u => F t (x,u) (probe j))
  size : ∀ j, ∀ t ∈ S, ∀ z ∈ ball 0 1, ‖F t z (probe j)‖ ≤ ε t
  real : ∀ j, ∀ t ∈ S, ∀ z ∈ ball 0 1, z ∈ R.prod (realVec ι) → IsReal (F t z (probe j))

namespace Tests
variable (h : Tests S R F ε)
include h

theorem holB : Hol S (derivativePart F) := by
  constructor
  · unfold derivativePart linearPart
    exact continuousOn_finsetSum _ fun j _ =>
      (row j).continuous.comp_continuousOn (((h.hol (some j)).joint).sub (h.hol none).joint)
  · intro t ht x hx
    unfold derivativePart linearPart
    exact DifferentiableAt.fun_sum fun j _ => (row (E := ι → ℂ) j).differentiableAt.comp x
      (((h.hol (some j)).diff t ht x hx).sub ((h.hol none).diff t ht x hx))

theorem bounds (ht : t ∈ S) {z : X × (ι → ℂ)} (hz : z ∈ ball 0 1) (i j : ι) :
    ‖linearPart (F t z) (Pi.single j 1) i‖ ≤ 2 * ε t := by
  rw [(h.affine _ ht _ hz).column, two_mul]
  exact (norm_le_pi_norm _ _).trans ((norm_sub_le _ _).trans
    (add_le_add (h.size (some j) t ht z hz) (h.size none t ht z hz)))

theorem linear_real (ht : t ∈ S) {z : X × (ι → ℂ)}
    (hz : z ∈ ball 0 1) (hr : z ∈ R.prod (realVec ι))
    {v : ι → ℂ} (hv : IsReal v) : IsReal (linearPart (F t z) v) := by
  intro i
  unfold linearPart
  rw [sum_apply, Finset.sum_apply,Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  change (v j * (F t z (Pi.single j 1) - F t z 0) i).im = 0
  have hm := ((h.real (some j) _ ht _ hz hr).sub (h.real none _ ht _ hz hr)) i
  simp only [probe] at hm
  rw [Complex.mul_im,hv,hm]
  ring

end Tests

end
end Tidal.Strip
