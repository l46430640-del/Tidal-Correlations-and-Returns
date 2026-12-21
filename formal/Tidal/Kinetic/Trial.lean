import Tidal.Kinetic.Orientation
import Tidal.Return.Initial

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Kinetic
noncomputable section
open scoped NNReal

open Real Turn
variable {q x y c t u : ℝ} {o : Orbit}

variable {ε : ℝ}

/-- Small-data family with R=1, p=n=ε and φ=ε² at a zero. -/
structure Trial (o : Orbit) (ε : ℝ) : Prop where
  pos : 0 < ε
  init : o.a = 0
  area : o.R 0 = 1
  zero : o.s 0 = 0
  kick : o.p 0 = ε
  lapse : o.n 0 = ε
  twist : o.φ 0 = ε^2

theorem trial (he : 0 < ε) : ∃ o, Trial o ε := by
  obtain ⟨o,ha,hr,hs,hp,hn,hφ⟩ :=
    State.start (s₀ := 0) (p₀ := ε) one_pos he (sq_pos_of_pos he) (by positivity)
  exact ⟨o,he,ha,hr,hs,hp,hn,hφ⟩

namespace Trial

theorem domain (h : Trial o ε) (ht : 0 ≤ t) : o.a ≤ t := h.init.trans_le ht

theorem start (h : Trial o ε) : o.e 0 = ε^2 ∧ o.h 0 = 3*ε/2 := by
  have hp := h.pos
  refine ⟨by simp [Orbit.e,h.kick,Orbit.j,h.zero],?_⟩
  simp [Orbit.h,H,h.lapse,h.kick,h.zero,h.twist]
  field_simp
  ring

theorem energy (h : Trial o ε) (ht : 0 ≤ t) : o.e t ≤ ε^2 := by
  rw [← h.start.1]
  apply decreases ht
  intro r hr
  have hi := h.domain hr.1
  refine ⟨_,o.de hi,mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
  linarith only [o.npos hi]

theorem bounds (h : Trial o ε) (ht : 0 ≤ t) :
    o.R t ≤ 1 ∧ o.n t ≤ ε ∧ o.φ t ≤ 4*ε^2 ∧ |o.p t| ≤ ε ∧ |o.j t| ≤ ε := by
  have hp := h.pos
  have hi := h.domain ht
  have hh := (o.h_le h.init.le ht).trans_eq h.start.2
  have he := h.energy ht
  refine ⟨(o.R_le h.init.le ht).trans_eq h.area,(o.n_le h.init.le ht).trans_eq h.lapse,
    ?_,?_,?_⟩
  · linarith only [o.constraint hi,positive hi,sq_nonneg (o.h t-2*o.n t),
      pow_le_pow_left₀ (o.hpos hi).le hh 2,sq_nonneg ε]
  · rw [← sq_le_sq₀ (abs_nonneg _) hp.le,sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
  · rw [← sq_le_sq₀ (abs_nonneg _) hp.le,sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

end Trial

end
end Tidal.Kinetic
