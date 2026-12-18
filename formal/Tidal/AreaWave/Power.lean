import Tidal.AreaWave.Speed

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! The two characteristic powers satisfy a linear maximum estimate.
All polarization self-interactions cancel in their derivatives. -/

def rays (v : Sheet) (p : Point) : Fin 2 → ℝ :=
  ![v p 2^2 + v p 4^2,v p 3^2 + v p 5^2]

theorem E_le (v : Sheet) (p : Point) : E v p ≤ ‖rays v p‖ := by
  have he : 2*E v p = rays v p 0 + rays v p 1 := by
    simp only [rays,E,w,y,u,z,Matrix.cons_val]
    ring
  have hi (i) : rays v p i ≤ ‖rays v p‖ := (le_abs_self _).trans (norm_le_pi_norm (rays v p) i)
  linarith [hi 0,hi 1]

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}


namespace Slab
variable (h : Slab f U v) (hp : p.1 ∈ U)
include h hp

theorem ray_diff : DifferentiableAt ℝ (rays v) p := by
  have hd := h.smooth hp
  apply (show ContDiffAt ℝ ∞ (rays v) p from ?_).differentiableAt (by simp)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [rays] <;> fun_prop

theorem transport (i : Fin 2) :
    ∃ b, March.dt (rays v) p i + b*March.dx (rays v) p i =
      (2*d v p-1)*rays v p i + cross v p := by
  have eq k j (g : Fin 2) (he : (fun r => rays v r g) =
      fun r => v r k^2+v r j^2) :
      ∀ q, fderiv ℝ (rays v) p q g =
        2*v p k*fderiv ℝ v p q k+2*v p j*fderiv ℝ v p q j := by
    intro q
    have he' := comp_coord (h.ray_diff hp) q g
    rw [he] at he'
    exact he'.unique ((h.coord hp q k).sq.add (h.coord hp q j).sq)
  unfold March.dt March.dx
  have hd : fderiv ℝ v p (1,0) = force (v p) - speeds (v p)*fderiv ℝ v p (0,1) :=
    h.flow hp
  fin_cases i
  · refine ⟨-a v p,?_⟩
    rw [eq 2 4 _ rfl,eq 2 4 _ rfl,hd]
    simp only [force,pack,speeds,Pi.sub_apply,Pi.mul_apply,rays,Fin.reduceFinMk,Matrix.cons_val,
      a,l,d,b,cross,w,y,u,z]
    ring
  · refine ⟨a v p,?_⟩
    rw [eq 3 5 _ rfl,eq 3 5 _ rfl,hd]
    simp only [force,pack,speeds,Pi.sub_apply,Pi.mul_apply,rays,Fin.reduceFinMk,Matrix.cons_val,
      a,l,d,b,cross,w,y,u,z]
    ring

omit hp
variable {B K : ℝ}

theorem initial_rays (s : Data f B) (x : ℝ) : ‖rays v (0,x)‖ ≤ 2*B^2 := by
  have hh i : (v (0,x) i)^2 ≤ B^2 := by
    rw [h.row0]
    exact sq_le_sq.mpr (((norm_le_pi_norm (f x) i).trans (s.start.small.head x)).trans
      (le_abs_self _))
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*B^2)).mpr
  intro i
  fin_cases i <;> simp only [rays,Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,
    Real.norm_eq_abs] <;> rw [abs_of_nonneg (by positivity)] <;>
    linarith [hh 2,hh 3,hh 4,hh 5]

theorem power_bound (s : Data f B) (ht : t ∈ U) (hK : 1 ≤ K)
    (hd : ∀ y ∈ uIcc 0 t, ∀ x, d v (y,x) ≤ K) (x : ℝ) :
    ‖rays v (t,x)‖ ≤ 2*B^2*exp ((2*K+3)*|t|) := by
  have hu := h.interval.uIcc_subset h.start ht
  have hg : March.Grows (rays v) 0 t 1 0 (2*K+2) := by
    refine ⟨fun _ hp => h.ray_diff (hu hp),?_,?_⟩
    · intro r hr x
      have he : v (r,x+1) = v (r,x) := h.period (hu hr) x
      simp only [March.slice,rays,he]
    intro p hp i
    obtain ⟨b,hb⟩ := h.transport (hu hp) i
    refine ⟨b,?_⟩
    rw [hb,zero_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hc : |2*d v p-1| ≤ 2*K+1 := by
      rw [abs_le]
      constructor <;> linarith [d_pos v p,show d v p ≤ K from hd _ hp p.2]
    have h1 := mul_le_mul hc (norm_le_pi_norm (rays v p) i) (abs_nonneg _) (by linarith)
    rw [Real.norm_eq_abs] at h1
    linarith [(cross_le v p).trans (E_le _ _)]
  have he := March.growth hg one_pos le_rfl (by linarith) (by positivity) (h.initial_rays s) x
  simpa only [zero_add,sub_zero,show 2*K+2+1 = 2*K+3 by ring] using he

theorem inner (ht : t ∈ U) (hr : |t| ≤ R) {r : ℝ} (hs : r ∈ uIcc 0 t) :
    r ∈ U ∧ |r| ≤ R :=
  ⟨h.interval.uIcc_subset h.start ht hs,(show |r| ≤ |t| by
    simpa only [sub_zero] using March.distance hs).trans hr⟩

end Slab

theorem powers {B : ℝ} (s : Data f B) (R : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {U v}, Slab f U v → ∀ t ∈ U, |t| ≤ R →
      ∀ x, d v (t,x) ≤ K ∧ ‖rays v (t,x)‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := caps s R
  refine ⟨max K (2*B^2*exp ((2*K+3)*R)),hK.trans (le_max_left ..),
    fun {U v} g t ht hr x => ⟨(h g t ht hr x).trans (le_max_left ..),?_⟩⟩
  apply le_trans _ (le_max_right ..)
  have ha := g.power_bound s ht hK (fun r hs =>
    h g r (g.inner ht hr hs).1 (g.inner ht hr hs).2) x
  apply ha.trans
  have : 0 ≤ 2*K+3 := by linarith
  gcongr

end
end Tidal.AreaWave
