import Tidal.Takeoff.Complex

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Realize Jets
open scoped ContDiff
abbrev Profile := Field → ℝ → ℝ
variable {m n k : ℕ} {p : Profile} {d : ℝ}

def encode (m : ℕ) (p : Profile) (d : ℝ) : Vector m
  | none => d
  | some (j,i) => iteratedDeriv i.val (p j) 0

def factor (p : Profile) (i : ℕ) := fun x => 2 * p .n x * (p .w x - (i:ℝ))

def slope (p : Profile) : ℕ → ℝ → ℝ
  | 0 => p .M
  | 1 => p .F
  | i+2 => slope p i + deriv (factor p i / slope p (i+1))

theorem encoded {j : Field} (hk : k < m) :
    encode m p d (pick m j k) = iteratedDeriv k (p j) 0 := by
  simp [pick,hk,encode]

theorem encoded_zero (p : Profile) (d : ℝ) (j : Field) (hm : 0 < m) :
    encode m p d (pick m j 0) = p j 0 := by rw [encoded hm,iteratedDeriv_zero]

theorem poly_jet (v : Vector m) (j : Field) :
    Local 0 (poly v j) ∧ ∀ k < m,
      (D (axis (Params m)))^[k] (poly v j) 0 = (v (pick m j k):ℂ) := by
  have he k : Local (0:Domain m) (Bounds.varied (embed v) (pick m j k)) :=
    .of_forall fun _ => (differentiableAt_const _).add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (pick m j k)).differentiableAt.comp
        (f := fun z : Domain m => z.2) _
        differentiableAt_snd)
  obtain ⟨ha,hb⟩ := taylor_spec (m := m) (p := (0:Params m))
    (c := fun k => Bounds.varied (embed v) (pick m j k)) (fun k _ => he k)
  exact ⟨ha,fun k hk => (hb k hk).trans (add_zero _)⟩

theorem contact (d : ℝ) (m : ℕ) (j : Field) (h : ContDiffAt ℝ ∞ (p j) 0) :
    Contact m (p j) (poly (encode m p d) j) := by
  obtain ⟨hl,he⟩ := poly_jet (encode m p d) j
  refine ⟨hl,poly_real _ _,h,line_smooth hl,?_⟩
  intro k hk
  have hv := he k hk
  rw [encoded hk] at hv
  rw [line_zero hl]
  exact (congrArg Complex.re hv).symm

structure Active (m : ℕ) (p : Profile) : Prop where
  smooth : ∀ j, ContDiffAt ℝ ∞ (p j) 0
  ne : ∀ k < m, slope p (k+1) 0 ≠ 0

namespace Active
variable (h : Active m p)
include h

theorem factors (d : ℝ) (i : ℕ) : Contact m (factor p i) (coeff (encode m p d) i) := by
  have hi : Contact m (fun _ => (i:ℝ)) (fun _ : Domain m => (i:ℂ)) := by
    simpa using (Contact.const (m := m) (n := m) (i:ℝ))
  have h₂ : Contact m (fun _ => 2) (fun _ : Domain m => 2) := by
    simpa using (Contact.const (m := m) (n := m) 2)
  exact (h₂.mul (contact d m .n (h.smooth .n))).mul
    ((contact d m .w (h.smooth .w)).sub hi)

theorem passes (d : ℝ) (hk : k ≤ m) (hn : n ≤ m) (hs : n + k ≤ m+1) :
    Contact n (slope p k) (forwardSlope (encode m p d) k) := by
  unfold forwardSlope
  induction k using Nat.twoStepInduction generalizing n with
  | zero => exact (contact d m .M (h.smooth .M)).mono hn
  | one => exact (contact d m .F (h.smooth .F)).mono hn
  | more i h₁ h₂ =>
    rw [slope,forward.eq_3]
    exact (h₁ (by omega) hn (by omega)).add
      (((h.factors d i).mono (by omega : n+1 ≤ m)).div
        (h₂ (by omega) (by omega) (by omega)) (h.ne i (by omega)) (by omega)).lower

theorem forward_value (d : ℝ) (hk : k < m) :
    forwardSlope (encode m p d) (k+1) 0 = (slope p (k+1) 0:ℂ) :=
  (h.passes (k := k+1) (n := 1) d (by omega) (by omega) (by omega)).value one_pos

end Active

end
end Tidal.Takeoff
