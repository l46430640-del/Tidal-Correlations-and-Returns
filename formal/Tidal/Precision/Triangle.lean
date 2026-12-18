import Tidal.Precision.Sensor
import Tidal.Rest.Prediction

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix

/-! The contrast at either cut is a ratio of two lengths in the
isosceles triangle. Which two modes interfere depends on the boost. -/

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y w : Z R} {H P h z q k a b c d : R}

theorem isosceles (hx : x = -(y+w)) (hy : ns x = ns y) :
    ns (Pencil.pair y w) = (ns y - ns w)^2 ∧
    ns (x-y) = 4*ns y-ns w ∧ ns (x-w) = ns y + 2*ns w := by
  subst x
  simp only [Pencil.pair,ns_eq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,sq] at hy ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination (2*(y.re*w.re+y.im*w.im) + y.re^2+y.im^2) * hy
  · linear_combination 2 * hy
  linear_combination 2 * hy

def common (H P h z : R) := ns (2*cx H*cx P) * (1 - 2*(point H P h z).re)

theorem common_pos (e : Sweep H P q k a b) (hu : h^2+z^2 = 1) :
    0 < common H P h z :=
  mul_pos (ns_pos.mpr (base_ne e)) (e.circle (e.radius_eq hu)).unit

theorem leg (e : Sweep H P q k a b) (hu : h^2+z^2 = 1)
    (hc : c = a ∨ c = b) : ns (side H P h z c) = common H P h z * c := by
  have ht := e.circle (e.radius_eq hu)
  rcases hc with rfl|rfl
  · rw [side,map_mul,ht.z_a,common]; ring
  rw [side,map_mul,ht.z_b,common]; ring

theorem third (e : Sweep H P q k a b) (hu : h^2+z^2 = 1)
    (hc : c = a ∨ c = b) (he : (point H P h z).re = Pencil.center a b c) :
    ns (leading H P h z a b) = common H P h z * c := by
  have hp : 0 < 4 - 2*c := by rcases hc with rfl|rfl <;> linarith [e.positive,e.gaps.1,e.gaps.2,e.sum]
  rw [Pencil.center,eq_div_iff hp.ne'] at he
  have hs : cx b+cx a = (1:Z R) := by rw [← map_add,add_comm,e.sum,map_one]
  have ht : leading H P h z a b = (2*cx H*cx P)*(1-2*point H P h z) := by
    rw [leading,side,side]
    linear_combination 2*cx H*cx P*hs
  rw [ht,map_mul ns (2*cx H*cx P),common,mul_assoc (ns _)]
  congr 1
  have hm := (e.circle (e.radius_eq hu)).radial
  rw [ns_eq] at hm ⊢
  simp only [two_mul,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  linear_combination 4*hm - he

theorem lengths (e : Sweep H P q k a b) (hu : h^2+z^2 = 1)
    (hc : c = a ∧ d = b ∨ c = b ∧ d = a)
    (he : (point H P h z).re = Pencil.center a b d) :
    let s := common H P h z
    let x := leading H P h z a b
    let y := side H P h z d
    let w := side H P h z c
    ns (Pencil.pair (side H P h z b) (side H P h z a)) = (s * |d-c|)^2 ∧
      ns (x-y) = s * (4*d-c) ∧ ns (x-w) = s * (d+2*c) := by
  have h₀ := third e hu (hc.imp And.right And.right |>.symm) he
  have hy := leg e hu (hc.imp And.right And.right |>.symm)
  have hw := leg e hu (hc.imp And.left And.left)
  have hx : leading H P h z a b = -(side H P h z d+side H P h z c) := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [leading,add_comm]
  have hm := isosceles hx (h₀.trans hy.symm)
  have hp : Pencil.pair (side H P h z b) (side H P h z a) =
      Pencil.pair (side H P h z d) (side H P h z c) := by
    rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Pencil.pair <;> ring
  dsimp only
  rw [hp,hm.1,hm.2.1,hm.2.2,hy,hw,mul_pow,sq_abs]
  exact ⟨by ring,by ring,by ring⟩

end
end Tidal.Precision
