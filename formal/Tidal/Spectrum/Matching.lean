import Tidal.Spectrum.Triple

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! Quantitative perturbation of a trace-free cubic. For each
root of either cubic the other cubic has a nearby root. Two
disjoint pairs suffice: the trace supplies the last pair. -/

variable {I J K L u v w x y z : ℂ} {d : ℝ}

def Match (I J x y z : ℂ) (d : ℝ) :=
  ∃ u v w, Split I J u v w ∧ ‖x-u‖ ≤ 2*d ∧ ‖y-v‖ ≤ 2*d ∧ ‖z-w‖ ≤ 2*d

theorem Match.flip (h : Match I J x z y d) : Match I J x y z d := by
  obtain ⟨u,v,w,hs,hx,hz,hy⟩ := h
  exact ⟨u,w,v,hs.flip,hx,hy,hz⟩

theorem matched (g : Split K L x y z) (h : Split I J u v w)
    (hx : ‖x-u‖ ≤ d) (hy : ‖y-v‖ ≤ d) : Match I J x y z d := by
  have hd := (norm_nonneg _).trans hx
  refine ⟨u,v,w,h,by linarith,by linarith,?_⟩
  have he : z-w = -((x-u)+(y-v)) := by linear_combination g.sum - h.sum
  rw [he,norm_neg,two_mul]
  exact (norm_add_le ..).trans (add_le_add hx hy)

theorem near_root (h : Split I J u v w) (hd : 0 ≤ d)
    (he : ‖x^3-I*x-J‖ ≤ d^3) : ‖x-u‖ ≤ d ∨ ‖x-v‖ ≤ d ∨ ‖x-w‖ ≤ d := by
  by_contra! hn
  rw [h.factor,norm_mul,norm_mul,pow_succ,sq] at he
  have hu := hd.trans_lt hn.1
  have hv := hd.trans_lt hn.2.1
  exact he.not_gt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (mul_le_mul hn.1.le hn.2.1.le hd hu.le) hn.2.2 hd (mul_pos hu hv))

def Residual (I J K L : ℂ) (d : ℝ) := ∀ x, Root K L x → ‖x^3-I*x-J‖ ≤ d^3

theorem after_one (g : Split K L x y z) (h : Split I J u v w) (hd : 0 ≤ d)
    (hp : Residual I J K L d) (hq : Residual K L I J d)
    (hx : ‖x-u‖ ≤ d) : Match I J x y z d := by
  rcases near_root h hd (hp _ g.mid) with hy|hy|hy
  · rcases near_root g hd (hq _ h.mid) with hv|hv|hv
    · rw [norm_sub_rev] at hv
      exact matched g h.flip.cycle.cycle hv hy
    · rw [norm_sub_rev] at hv
      exact matched g h hx hv
    · rw [norm_sub_rev] at hv
      exact (matched g.flip h hx hv).flip
  · exact matched g h hx hy
  exact matched g h.flip hx hy

theorem pairing (g : Split K L x y z) (hd : 0 ≤ d)
    (hp : Residual I J K L d) (hq : Residual K L I J d) : Match I J x y z d := by
  obtain ⟨u,v,w,h⟩ := split I J
  rcases near_root h hd (hp _ g.left) with hx|hx|hx
  · exact after_one g h hd hp hq hx
  · exact after_one g h.cycle hd hp hq hx
  exact after_one g h.cycle.cycle hd hp hq hx

theorem by_coefficients (he : ‖K-I‖*(1+‖K‖+‖L‖)+‖L-J‖ ≤ d^3) :
    Residual I J K L d := by
  intro x hx
  have hh : x^3-I*x-J = (K-I)*x+(L-J) := by unfold Root at hx; linear_combination hx
  rw [hh]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_left hx.bound (norm_nonneg _)) _) he

end
end Tidal.Spectral
