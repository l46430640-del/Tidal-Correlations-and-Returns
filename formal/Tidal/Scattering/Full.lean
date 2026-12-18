import Tidal.Scattering.Skew
import Tidal.Liouville.Labels

open Set Filter Topology Real
namespace Tidal.Scattering
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness MeasureTheory
open scoped Classical

/-! Canonical coordinates in a lift of the three-torus. At both
ends their order here is (m,k), (angle,pi), (xi,eta). -/

variable {o : Orbit} {c : ℝ}

def state : Space ≃ StateAt where
  toFun z := ⟨z.2 0,z.2 1,z.1.1 0,z.1.1 1,z.1.2⟩
  invFun d := ((![d.m,d.k],d.s),![d.x,d.y])
  left_inv z := by
    apply Prod.ext
    · refine Prod.ext ?_ rfl
      ext i
      fin_cases i <;> rfl
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

def Reversible (o : Orbit) (c : ℝ) :=
  ∃ e : Space ≃ₜ Space, MeasurePreserving e volume volume ∧
    ∀ z w, Ends o c (state z) (state w) ↔ e z = w

theorem lift (h : Terminal o) (e : Launch ≃ₜ Launch)
    (he : (e : Launch → Launch) = transfer o (polar o c)) (hv : MeasurePreserving e volume volume) :
    Reversible o c := by
  obtain ⟨x,hx,ht⟩ := translations h c
  obtain ⟨s,hs,h₁⟩ := slide_homeo hx
  obtain ⟨⟨l,hl,ha⟩,hb⟩ := potential h.decay h.zero c
  let g (m : Plane) (y : ℝ) := l y*m 0+2*o.n o.a*m 1
  obtain ⟨r,hr,h₂⟩ := adjust_homeo (g := g) (by unfold g Function.uncurry; fun_prop)
  let F := s.trans ((e.trans r).prodCongr (Homeomorph.refl Plane))
  have hf (z : Space) : F z = (adjust g (transfer o (polar o c) z.1),z.2+x z.1) := by
    change (r (e (s z).1),(s z).2) = _
    rw [hs,hr,he]
    rfl
  have arrival (z : Space) : Ends o c (state z) (state (F z)) := by
    rw [hf]
    have hu := h.arrives (marks o c z.1) z.1.2
    have hq := tendsto_pi_nhds.mp hu 0
    refine ⟨rfl,rfl,((ht z.1).1).const_add _,((ht z.1).2).const_add _,hq,?_⟩
    have hp := ((tendsto_pi_nhds.mp hu 1).add ((ha hq).mul_const (z.1.1 0))).add
      (hb.mul_const (z.1.1 1))
    rw [add_assoc] at hp
    exact hp
  refine ⟨F,((h₂.comp hv).prod (MeasurePreserving.id (volume : Measure Plane))).comp h₁,?_⟩
  intro z w
  constructor
  · exact fun hw => state.injective ((h.unique_limit c (state z)).unique (arrival z) hw)
  rintro rfl
  exact arrival z

end
end Tidal.Scattering
