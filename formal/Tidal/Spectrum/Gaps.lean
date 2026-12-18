import Tidal.Spectrum.Modes

open Set Filter Topology Real
namespace Tidal.Spectral
noncomputable section
open Turn Tidal.Frame Residue Tides
open scoped Classical

/-! The largest eigenvalue at an era crossing can be selected
without following any of the roots from an earlier time. -/

open Pencil

variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {H P h z q k a b : R}

def leading (H P h z a b : R) := -(side H P h z b+side H P h z a)

structure Simple {F : Type} (x y z : F) : Prop where
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z

theorem Simple.rotate {F : Type} {x y z : F} (h : Simple x y z) :
    Simple z x y := ⟨h.xz.symm,h.yz.symm,h.xy⟩

theorem base_ne (e : Sweep H P q k a b) : 2*cx H*cx P ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero ((map_ne_zero _).mpr e.pos.ne')) ((map_ne_zero _).mpr e.nz)

theorem third_gap (e : Sweep H P q k a b) (hu : h^2+z^2 = 1) :
    ns (side H P h z b) < ns (side H P h z a) := by
  have he := e.circle (e.radius_eq hu)
  rw [side,side,map_mul,map_mul ns (2*cx H*cx P) (_-cx a),he.z_a,he.z_b]
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right he.gap he.unit) (ns_pos.mpr (base_ne e))

theorem distinct (e : Sweep H P q k a b) (hu : h^2+z^2 = 1) (hz : z ≠ 0) :
    Simple (leading H P h z a b) (side H P h z b) (side H P h z a) := by
  have hh := right_ne_zero_of_mul (e.direction (h := h) hz).ne'
  have hm (t : R) : leading H P h z a b ≠ side H P h z t := by
    intro he
    simp only [leading,side,← mul_add,← mul_neg] at he
    have hi := congrArg QuadraticAlgebra.im (mul_left_cancel₀ (base_ne e) he)
    simp only [QuadraticAlgebra.im_sub,QuadraticAlgebra.im_neg,QuadraticAlgebra.im_add,
      cx,QuadraticAlgebra.algebraMap_im] at hi
    exact hh (by linear_combination -hi/3)
  exact ⟨hm b,hm a,fun he => (third_gap e hu).ne (congrArg ns he)⟩

theorem singled (e : Sweep H P q k a b) (hu : h^2+z^2 = 1)
    (hc : (point H P h z).re = center a b b) :
    ns (leading H P h z a b) < ns (side H P h z a) := by
  have he := e.circle (e.radius_eq hu)
  have hh := he.tests.2.mpr hc
  let m := mu a b (point H P h z)
  have hm : leading H P h z a b = (-1)*(1+m)*side H P h z b := by
    have hw : side H P h z a = m*side H P h z b := by
      rw [side,side,mul_left_comm m,show m = mu a b (point H P h z) from rfl,mu,div_mul_cancel₀ _ he.base]
    rw [leading,hw]
    ring
  have hn : ns (-1 : Z R) = 1 := by simp
  rw [hm,map_mul,map_mul,hn,show ns (1+m) = 1 from hh,one_mul,one_mul]
  exact third_gap e hu

variable {ι : Type} {s : Scale ι} {I J F G U : ι → ℂ} {X Y Z₀ : Z s.K}

theorem read_ne (hf : CRead s F X) (hg : CRead s G Y) (h : X ≠ Y) :
    ∀ᶠ i in s.u, F i ≠ G i :=
  ((hf.sub hg).nonzero (sub_ne_zero.mpr h)).mono fun _ h => sub_ne_zero.mp h

theorem read_lt (hf : CRead s F X) (hg : CRead s G Y) (h : ns X < ns Y) :
    ∀ᶠ i in s.u, ‖F i‖ < ‖G i‖ := by
  filter_upwards [hf.normSq.lt hg.normSq h] with i hi
  rwa [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, sq_lt_sq₀
    (norm_nonneg _) (norm_nonneg _)] at hi

theorem read_simple (hf : CRead s F X) (hg : CRead s G Y) (hu : CRead s U Z₀) (h : Simple X Y Z₀) :
    ∀ᶠ i in s.u, Simple (F i) (G i) (U i) := by
  filter_upwards [read_ne hf hg h.xy,read_ne hf hu h.xz,read_ne hg hu h.yz]
    with i ha hb hc using ⟨ha,hb,hc⟩

end
end Tidal.Spectral
