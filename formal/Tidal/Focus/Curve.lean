import Tidal.Volterra.Evaluate
import Tidal.Weaver.Directions

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Focus
noncomputable section
open scoped NNReal

open Real Volterra
open scoped ContDiff Classical


abbrev V := Trajectory ℝ
abbrev I := unitInterval

def fixed (a : ℝ) : V := ContinuousMap.const _ a
def date : V := ⟨Subtype.val,continuous_subtype_val⟩
def Rate (x y : V) := ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (extend x) (extend y t) t
def total (x : V) := integral x 1

variable {a b c d k z P t u₀ v₀ : ℝ} {x y r p q u v f g : V}

@[simp] theorem fixed_apply (a : ℝ) (t : I) : fixed a t = a := rfl
@[simp] theorem date_apply (t : I) : date t = t := rfl

theorem Rate.eq {z' : V} (h : Rate x y) (e : ∀ t, y t = z' t) : Rate x z' :=
  (show y = z' from ContinuousMap.ext e) ▸ h

theorem Rate.add (hx : Rate x y) (hu : Rate u v) : Rate (x+u) (y+v) :=
  fun t ht => (hx t ht).add (hu t ht)
theorem Rate.sub (hx : Rate x y) (hu : Rate u v) : Rate (x-u) (y-v) :=
  fun t ht => (hx t ht).sub (hu t ht)
theorem Rate.mul (hx : Rate x y) (hu : Rate u v) : Rate (x*u) (y*u+x*v) :=
  fun t ht => (hx t ht).mul (hu t ht)
theorem constant (a : ℝ) : Rate (fixed a) 0 :=
  fun t _ => hasDerivAt_const t a
theorem clock : Rate date 1 := by
  intro t ht
  apply (hasDerivAt_id' t).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact extend_eq date ⟨s,Ioo_subset_Icc_self hs⟩
theorem primitive (x : V) : Rate (integral x) x := fun _ ht => evolves x ht

theorem Rate.recover (hx : Rate x y) (t : I) : integral y t = x t-x 0 :=
  fundamental hx t

theorem Rate.charge (hx : Rate x y) : total y = x 1-x 0 := hx.recover 1

theorem Rate.equation : Rate x y ↔ x = fixed (x 0) + integral y :=
  (relation rfl).symm

theorem Rate.at_time (h : Rate x y) (t : I) (ht : (t:ℝ) ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (extend x) (y t) t := (h t ht).congr_deriv (extend_eq y t)

theorem rate (h : ∀ t : I, (t:ℝ) ∈ Ioo (0:ℝ) 1 → HasDerivAt (extend x) (y t) t) :
    Rate x y := by
  intro t ht
  let i : I := ⟨t,Ioo_subset_Icc_self ht⟩
  exact (h i ht).congr_deriv (extend_eq y i).symm

theorem total_add (x y : V) : total (x+y) = total x+total y := by simp [total]
theorem total_sub (x y : V) : total (x-y) = total x-total y := by simp [total]

end
end Tidal.Focus
