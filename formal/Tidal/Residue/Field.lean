import Tidal.Residue.Size

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

namespace Scale
variable {ι : Type} (s : Scale ι)

def ring : Subring s.G where
  carrier := {x | s.Moderate x}
  zero_mem' := zero_small.moderate
  one_mem' := one_moderate
  add_mem' := Moderate.add
  mul_mem' := Moderate.mul
  neg_mem' := fun {_} hx a ha => by rw [abs_neg]; exact hx a ha

def ideal : Ideal s.ring where
  carrier := {x | s.Small x.val}
  zero_mem' := zero_small
  add_mem' := fun {_ _} hx hy => Small.add hx hy
  smul_mem' := fun x _ hy => Small.left x.property hy

instance maximal : s.ideal.IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  refine ⟨not_one,fun J x _ hx hj => ?_⟩
  let y : s.ring := ⟨x.val⁻¹,not_small hx⟩
  have hn : x.val ≠ 0 := fun h => hx (show s.Small x.val by rw [h]; exact zero_small)
  have he : y*x = 1 := Subtype.ext (inv_mul_cancel₀ hn)
  exact he ▸ J.mul_mem_left y hj

def K := s.ring ⧸ s.ideal

instance : Field s.K := Ideal.Quotient.field _

set_option backward.isDefEq.respectTransparency.types false in
instance convex : ∀ x, OrdConnected (Quotient.mk (Submodule.quotientRel s.ideal) ⁻¹' {x}) := by
  refine fun x => ⟨?_⟩
  rintro x rfl y hy z ⟨hx,hyz⟩
  rw [mem_preimage,mem_singleton_iff,Quotient.eq,Submodule.quotientRel_def] at hy ⊢
  obtain ⟨a,ha,he⟩ := (show s.Small (y.val-x.val) from hy)
  change s.Small (z.val-x.val)
  refine ⟨a,ha,?_⟩
  have hh : 0 ≤ z.val-x.val := sub_nonneg.mpr hx
  rw [abs_of_nonneg hh]
  exact (sub_le_sub (show z.val ≤ y.val from hyz) le_rfl).trans ((le_abs_self _).trans he)

set_option backward.isDefEq.respectTransparency.types false in
instance : LinearOrder s.K :=
  haveI := Classical.decRel fun x y : s.ring =>
    letI := Submodule.quotientRel s.ideal
    x ≈ y
  inferInstanceAs (LinearOrder (Quotient (Submodule.quotientRel s.ideal)))

def reduce : s.ring →+* s.K := Ideal.Quotient.mk _

theorem monotone : Monotone s.reduce := Quotient.mk_monotone

variable {s}

theorem equal {x y : s.ring} : s.reduce x = s.reduce y ↔ s.Small (x.val-y.val) :=
  Ideal.Quotient.eq

theorem reduce_zero {x : s.ring} : s.reduce x = 0 ↔ s.Small x.val := by
  rw [← map_zero s.reduce,equal]
  change s.Small (x.val-0) ↔ _
  rw [sub_zero]

theorem reduce_le {x y : s.ring} : s.reduce x ≤ s.reduce y ↔ x ≤ y ∨ s.reduce x = s.reduce y := by
  apply (Quotient.mk_le_mk (s := Submodule.quotientRel s.ideal)).trans
  rw [← Quotient.eq_iff_equiv]
  rfl

theorem onto (x : s.K) : ∃ y : s.ring, s.reduce y = x := Ideal.Quotient.mk_surjective x

private theorem product {x y z : s.K} (hx : 0 ≤ x) (hy : y ≤ z) : x*y ≤ x*z := by
  obtain ⟨a,rfl⟩ := onto x
  obtain ⟨b,rfl⟩ := onto y
  obtain ⟨d,rfl⟩ := onto z
  rw [← map_zero s.reduce,reduce_le] at hx
  rcases hx with hx|hx
  · rcases reduce_le.mp hy with hy|hy
    · rw [← map_mul,← map_mul]
      have he := mul_le_mul_of_nonneg_left (show b.val ≤ d.val from hy) (show 0 ≤ a.val from hx)
      exact s.monotone he
    rw [hy]
  rw [← hx,map_zero,zero_mul,zero_mul]

instance : IsOrderedRing s.K where
  zero_le_one := by rw [← map_zero s.reduce,← map_one s.reduce]; exact s.monotone (zero_le_one (α := s.G))
  add_le_add_left x y h z := by
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    obtain ⟨d,rfl⟩ := onto z
    rcases reduce_le.mp h with hl|he
    · rw [← map_add,← map_add]
      exact s.monotone (add_le_add (show a.val ≤ b.val from hl) (le_refl d.val))
    rw [he]
  mul_le_mul_of_nonneg_left _ hx _ _ h := product hx h
  mul_le_mul_of_nonneg_right := by
    intro x hx y z h
    rw [mul_comm y,mul_comm z]
    exact product hx h

end Scale

end
end Tidal.Residue
