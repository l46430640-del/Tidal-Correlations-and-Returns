import Tidal.Dual.Rotation

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! For each nonzero signed radius the angular map traverses
the entire hyperbolic circle exactly once. -/

open scoped UpperHalfPlane
local instance : Fact (0 < Weaver.L) := ⟨Weaver.pos⟩

theorem periodic (s : ℝ) : Function.Periodic (map s) Weaver.L := by
  intro x
  by_cases h : s = 0
  · subst s
    exact (center _).trans (center x).symm
  apply (same_point h ..).mpr
  unfold Torus.base
  rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]

def circle (s : ℝ) : Torus.Angle → ℍ := (periodic s).lift

theorem continuous (s : ℝ) : Continuous (circle s) := by
  have h := Torus.circles.1.isLocalHomeomorph
  rw [(h.isOpenMap.isQuotientMap h.continuous (fun x => QuotientAddGroup.mk_surjective x)).continuous_iff,
    UpperHalfPlane.isEmbedding_coe.continuous_iff]
  have he : UpperHalfPlane.coe ∘ circle s ∘ Torus.base =
      fun x => (χ s x : ℂ) + (Y s x : ℂ)*Complex.I := by
    funext x
    exact (Complex.re_add_im ((map s x : ℍ) : ℂ)).symm
  rw [he]
  have hc : Continuous (cone s) := by unfold cone; fun_prop
  have hn : ∀ x, cone s x ≠ 0 := fun x => (cone_pos ..).ne'
  have hχ : Continuous (χ s) := (continuous_sin.div hc hn).mul continuous_const
  have hY : Continuous (Y s) := continuous_const.div hc hn
  fun_prop

theorem once {s : ℝ} (hs : s ≠ 0) :
    IsClosedEmbedding (circle s) ∧ range (circle s) = Metric.sphere (map 0 0) |s| := by
  constructor
  · apply (continuous s).isClosedEmbedding
    intro a b
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective b
    exact (same_point hs x y).mp
  ext z
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact Metric.mem_sphere.mpr (distance s x)
  intro h
  obtain ⟨x,hx⟩ := around hs (Metric.mem_sphere.mp h)
  exact ⟨Torus.base x,hx⟩

end
end Tidal.Dual
