import Tidal.Areal.Inverse

open Set Filter Topology Real
namespace Tidal.Areal
noncomputable section
open Turn State Flux MeasureTheory
open scoped Classical

/-! Even when the area at the crossing is a variable, its
initial-slice coordinates have a simple four-dimensional Jacobian. -/

open Tidal.Generic

def source (A : ℝ) (α : Screen → State) (u : Screen) := drop (recover A (α u))
def returned (A : ℝ) (α : Screen → State) (u v : Screen) :=
  0 < v 2 ∧ ∃ t > 0, flow t (initial A v) = α u

def valid (A : ℝ) (α : Screen → State) := α ⁻¹' accessible A

variable {A B : ℝ} {α : Screen → State} {u v : Screen} {L : Slice}

theorem returns (hu : u ∈ valid A α) : returned A α u (source A α u) := by
  have hh := Function.invFunOn_pos (show α u ∈ accessible A from hu)
  exact ⟨hh.1.2,_,hh.1.1,hh.2⟩

theorem encode {t : ℝ} (ht : 0 < t) (hv : 0 < v 2)
    (h : flow t (initial A v) = α u) :
    u ∈ valid A α ∧ source A α u = v ∧ recover A (α u) 0 = t := by
  let z : State := Fin.cons t v
  have he : drop z = v := by ext i; simp [z,drop]
  have hz : z ∈ allowed := ⟨ht,by rwa [he]⟩
  have hd : fromSlice A z = α u := by rw [fromSlice,tube,he]; exact h
  have hr : recover A (α u) = z := hd ▸ (inj A).leftInvOn_invFunOn hz
  exact ⟨⟨_,hz,hd⟩,by rwa [source,hr],by rw [hr]; rfl⟩

theorem returned_iff :
    returned A α u v ↔ u ∈ valid A α ∧ source A α u = v := by
  constructor
  · rintro ⟨hv,t,ht,h⟩
    obtain ⟨hu,he,_⟩ := encode ht hv h
    exact ⟨hu,he⟩
  rintro ⟨hu,rfl⟩
  exact returns hu

theorem projected (hu : u ∈ valid A α) (hl : HasStrictFDerivAt α L u) :
    ∃ D : Block, HasStrictFDerivAt (source A α) D u ∧
      D.det = (column (field (α u)) L).det := by
  obtain ⟨_,P,hp,hd,hv⟩ := recovery (show α u ∈ accessible A from hu)
  exact ⟨_,drop.hasStrictFDerivAt.comp u (hp.comp u hl),
    (restriction P _ L hv).trans (by rw [hd,one_mul])⟩

theorem cross_jacobian (hu : u ∈ valid A crossing) :
    ∃ D : Block, HasStrictFDerivAt (source A crossing) D u ∧ D.det = -u 1 := by
  obtain ⟨D,hD,h⟩ := projected hu (cross_deriv u)
  exact ⟨D,hD,h.trans (cross_det u)⟩

theorem area_jacobian (hu : u ∈ valid A (initial B)) (hn : 0 < u 2) :
    ∃ D : Block, HasStrictFDerivAt (source A (initial B)) D u ∧ D.det = 1 := by
  obtain ⟨D,hD,h⟩ := projected hu (init_deriv hn)
  exact ⟨D,hD,h.trans (init_det hn B)⟩

theorem unique {s t : ℝ} {x : State} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : flow s x 0 = flow t x 0) : s = t := (increasing x).injOn hs ht he

theorem no_repetition (B : ℝ) :
    InjOn (source A (initial B)) (valid A (initial B) ∩ {v | 0 < v 2}) := by
  intro u hu v hv he
  obtain ⟨_,s,hs,h₁⟩ := returns hu.1
  obtain ⟨_,t,ht,h₂⟩ := returns hv.1
  rw [he] at h₁
  have hz : s = t := unique hs.le ht.le (by rw [h₁,h₂]; rfl)
  rw [hz] at h₁
  exact init_inj hu.2 hv.2 (h₁.symm.trans h₂)

end
end Tidal.Areal
