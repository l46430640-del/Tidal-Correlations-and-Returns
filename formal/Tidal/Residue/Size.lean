import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

/-! Fix an arbitrary ultrafilter of ever later observations. We
discard only exponentially small errors. Subexponential separations,
such as an inverse power of log T, survive as strict inequalities. -/

structure Scale (ι : Type) where
  u : Ultrafilter ι
  height : ι → ℝ
  top : Tendsto height u atTop

namespace Scale
variable {ι : Type} (s : Scale ι)

abbrev G := Germ (s.u : Filter ι) ℝ
def grow (a : ℝ) : s.G := (fun i => exp (a*s.height i) : ι → ℝ)
def Moderate (x : s.G) := ∀ a : ℝ, 0 < a → |x| ≤ s.grow a
def Small (x : s.G) := ∃ a : ℝ, a < 0 ∧ |x| ≤ s.grow a

theorem grow_add (a b : ℝ) : s.grow (a+b) = s.grow a*s.grow b :=
  Germ.coe_eq.mpr (.of_forall fun i => by simp [add_mul,exp_add])

theorem grow_zero : s.grow 0 = 1 :=
  Germ.coe_eq.mpr (.of_forall fun i => by simp)

theorem grow_pos (a : ℝ) : 0 < s.grow a :=
  Germ.coe_pos.mpr (.of_forall fun _ => exp_pos _)

theorem strict : StrictMono s.grow := by
  intro a b h
  apply Germ.coe_lt.mpr
  filter_upwards [s.top.eventually (eventually_gt_atTop 0)] with i hi
  exact exp_lt_exp.mpr (mul_lt_mul_of_pos_right h hi)

theorem grows (x : ℝ) {a : ℝ} (ha : 0 < a) : (Germ.const x : s.G) < s.grow a :=
  Germ.coe_lt.mpr ((tendsto_exp_atTop.comp (s.top.const_mul_atTop ha)).eventually
    (eventually_gt_atTop x))

theorem absorb {a b : ℝ} (ha : a < b) :
    s.grow a + s.grow a ≤ s.grow b := by
  have h : (2:s.G) < s.grow (b-a) := by
    have hh := s.grows 2 (sub_pos.mpr ha)
    simpa using hh
  have he := mul_le_mul_of_nonneg_right h.le (s.grow_pos a).le
  rwa [two_mul,← grow_add,sub_add_cancel] at he

variable {s} {x y : s.G}

theorem Moderate.add (hx : s.Moderate x) (hy : s.Moderate y) : s.Moderate (x+y) := by
  intro a ha
  exact (abs_add_le ..).trans ((add_le_add (hx _ (half_pos ha)) (hy _ (half_pos ha))).trans
    (s.absorb (half_lt_self ha)))

theorem Moderate.mul (hx : s.Moderate x) (hy : s.Moderate y) : s.Moderate (x*y) := by
  intro a ha
  rw [abs_mul]
  exact (mul_le_mul (hx _ (half_pos ha)) (hy _ (half_pos ha)) (abs_nonneg _) (s.grow_pos _).le).trans_eq
    (by rw [← grow_add,add_halves])

theorem Small.moderate (hx : s.Small x) : s.Moderate x := by
  obtain ⟨b,hb,he⟩ := hx
  exact fun a ha => he.trans (s.strict (hb.trans ha)).le

theorem Small.add (hx : s.Small x) (hy : s.Small y) : s.Small (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨b,hb,hy⟩ := hy
  let c := max a b
  have hc : c < 0 := max_lt ha hb
  refine ⟨c/2,by linarith,(abs_add_le ..).trans ?_⟩
  exact (add_le_add (hx.trans (s.strict.monotone (le_max_left a b)))
    (hy.trans (s.strict.monotone (le_max_right a b)))).trans (s.absorb (by linarith))

theorem Small.left (hx : s.Moderate x) (hy : s.Small y) : s.Small (x*y) := by
  obtain ⟨b,hb,hy⟩ := hy
  refine ⟨-b/2+b,by linarith,?_⟩
  rw [abs_mul,grow_add]
  exact mul_le_mul (hx _ (by linarith)) hy (abs_nonneg _) (s.grow_pos _).le

theorem not_small (hx : ¬ s.Small x) : s.Moderate x⁻¹ := by
  intro a ha
  have hh : s.grow (-a) < |x| := lt_of_not_ge fun h => hx ⟨_,neg_lt_zero.mpr ha,h⟩
  rw [abs_inv,inv_le_iff_one_le_mul₀ ((s.grow_pos _).trans hh)]
  have he := mul_lt_mul_of_pos_left hh (s.grow_pos a)
  rw [← grow_add,add_neg_cancel,grow_zero] at he
  exact he.le

theorem zero_small : s.Small 0 := ⟨-1,by norm_num,by rw [abs_zero]; exact (s.grow_pos _).le⟩
theorem one_moderate : s.Moderate 1 := by
  intro a ha
  rw [abs_one,← s.grow_zero]
  exact (s.strict ha).le

theorem not_one : ¬ s.Small 1 := by
  rintro ⟨a,ha,he⟩
  rw [abs_one,← s.grow_zero] at he
  exact (s.strict ha).not_ge he

end Scale

end
end Tidal.Residue
