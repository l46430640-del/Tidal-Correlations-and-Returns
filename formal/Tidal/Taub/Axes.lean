import Tidal.Taub.Semicircle

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

open Axis

namespace Transition

/-- One ordering for the whole transition. If the two transverse axes
are exchanged, reversing the first axis preserves orientation. -/
structure Axes (m : Profile) (a b : ℝ) (i j : Fin 3) : Prop where
  order : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  readings : ∀ u, let r := (m.state u).rates;
    -gamma r X O X = m.y u ∧
    -gamma r (space i) O (space i) = a-m.y u ∧
    -gamma r (space j) O (space j) = b-m.y u ∧
    bracket r (space i) (space j) X = (if i = 1 then 1 else -1)*2*m.zeta u ∧
    m.roots u 0 = m.Z u*(1-2*m.Z u) ∧
    m.roots u i = m.Z u*(m.Z u-b) ∧ m.roots u j = m.Z u*(m.Z u-a)

variable {m : Profile} {q k a b : ℝ} (e : Transition m q k a b)
include e

theorem axes : ∃ i j, Axes m a b i j := by
  rcases e.axis with h|h
  · refine ⟨1,2,.inl ⟨rfl,rfl⟩,fun u => ?_⟩
    have hh : (1:ℂ)-m.N = b := by exact_mod_cast (by linarith [e.sum] : 1-m.N = b)
    have hx := m.expansion u
    simp [space,Profile.roots,hh]
    exact ⟨hx.1,h ▸ hx.2.1,by rw [hx.2.2.1]; linarith [e.sum],
      hx.2.2.2.2.2.2.1,by simp [h]⟩
  refine ⟨2,1,.inr ⟨rfl,rfl⟩,fun u => ?_⟩
  have hh : (1:ℂ)-m.N = a := by exact_mod_cast (by linarith [e.sum] : 1-m.N = a)
  have hx := m.expansion u
  simp [space,Profile.roots,hh]
  exact ⟨hx.1,by rw [hx.2.2.1]; linarith [e.sum],h ▸ hx.2.1,
    by simp [bracket,Profile.state,Polar.rates,Profile.zeta], by simp [h]⟩

theorem quotients {i j : Fin 3} (hx : Axes m a b i j) (u : ℝ) :
    m.roots u i ≠ 0 ∧ m.roots u j/m.roots u i = μ m a b u ∧
    m.roots u 0/m.roots u i = -(1+μ m a b u) := by
  have hz : m.Z u ≠ 0 := fun h => e.nz u (by rw [h]; rfl)
  have hb : m.Z u - b ≠ 0 := fun h =>
    e.nz u (by rw [sub_eq_zero.mp h,Complex.ofReal_im])
  obtain ⟨_,_,_,_,h₀,h₁,h₂⟩ := hx.readings u
  rw [h₀,h₁,h₂,μ,Cuts.mu,mul_div_mul_left _ _ hz,mul_div_mul_left _ _ hz]
  refine ⟨mul_ne_zero hz hb,rfl,?_⟩
  have he : (a:ℂ)+b = 1 := by exact_mod_cast e.sum
  field_simp
  linear_combination -he

end Transition

end
end Tidal.Taub
