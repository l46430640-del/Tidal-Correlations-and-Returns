import Tidal.Dual.Ambient

open Set Filter Topology Real
namespace Tidal.Dual
noncomputable section
open Tidal.Frame Turn
open scoped Classical

/-! The scalar evolution is equivalent to the two tangential
wave equations. The converse remains valid at s = 0. -/

variable {s p : ℝ → ℝ} {a t : ℝ}

def tension (s p : ℝ → ℝ) (R t x : ℝ) : Vec :=
  deriv (fun u => p u • radial (s u) x) t - R^2 • deriv (angular (s t)) x

theorem split (hs : HasDerivAt s (p t) t) (hp : HasDerivAt p a t) (R x : ℝ) :
    tension s p R t x =
      (p t^2-R^2*sinh (s t)^2) • P (s t) x +
      (a+R^2*sinh (s t)*cosh (s t)) • radial (s t) x := by
  have hd : HasDerivAt (fun u => p u • radial (s u) x)
      (p t • p t • P (s t) x + a • radial (s t) x) t :=
    hp.smul (radial_deriv hs x)
  rw [tension,hd.deriv,(xxP ..).deriv]
  module

theorem wave_iff (hs : HasDerivAt s (p t) t) (hp : HasDerivAt p a t) (R x : ℝ) :
    (∃ c : ℝ, tension s p R t x = c • P (s t) x) ↔
      a = -R^2*sinh (s t)*cosh (s t) := by
  rw [split hs hp]
  constructor
  · rintro ⟨c,h⟩
    have hv := congrArg (lorentz (radial (s t) x)) h
    obtain ⟨_,h1,h2,_⟩ := metric (s t) x
    simp only [lorentz,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at hv h1 h2
    linear_combination -hv + (p t^2 - R^2*sinh (s t)^2-c)*h1 +
      (a+R^2*sinh (s t)*cosh (s t))*h2
  rintro rfl
  rw [show -R^2*sinh (s t)*cosh (s t)+R^2*sinh (s t)*cosh (s t) = 0 by ring,
    zero_smul,add_zero]
  exact ⟨_,rfl⟩

theorem wave {o : Orbit} (h : o.a ≤ t) (x : ℝ) :
    tension o.s o.p (o.R t) t x = (o.p t^2-o.j t^2) • P (o.s t) x := by
  rw [split (o.flow t h).hs (o.flow t h).hp]
  unfold Orbit.j
  module

end
end Tidal.Dual
