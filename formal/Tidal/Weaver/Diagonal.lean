import Tidal.Weaver.Waves

open Set Filter Topology Real
namespace Tidal.Weaver
noncomputable section
open Tidal.Domain
open scoped ContDiff Classical

theorem recombine (R m φ w u y z f q a b d : ℝ) (hd : φ*m^2/2=d) :
    reaction R (pack m φ w u y z f q a b) =
    pack (d*m) ((2-(w^2+u^2+y^2+z^2)/2-d)*φ)
      (d*w+u^2-z^2) (d*u-(1+w)*u+y*z) (d*y-y) (d*z+w*z-y*u)
      (-w*f) (R*f*u) (-q*φ*m) (φ*m) := by
  simp only [reaction,pack,Matrix.cons_val,hd,
    show (w+y+(w-y))/2=w by ring,show (w+y-(w-y))/2=y by ring,
    show (u+z+(u-z))/2=u by ring,show (u+z-(u-z))/2=z by ring]
  ring_nf

open Tidal.Weaver.Metric
variable {g : Metric} {p : Point}
namespace Development
variable (s : Cylinder g) (hp : 0 < p.1)
include s hp

theorem reaction_eq :
    reaction p.1 (g.state p) =
    pack (g.d p*g.m p) ((2-g.E p/2-g.d p)*g.φ p)
      (g.d p*g.w p+g.u p^2-g.z p^2) (g.d p*g.u p-(1+g.w p)*g.u p+g.y p*g.z p)
      (g.d p*g.y p-g.y p) (g.d p*g.z p+g.w p*g.z p-g.y p*g.u p)
      (-g.w p*g.F p) (p.1*g.F p*g.u p) (-g.A p*g.φ p*g.m p) (g.φ p*g.m p) := by
  apply recombine
  have := s.mpos hp
  unfold d φ
  field_simp

theorem diagonal (i : Fin 10) :
    Along p (time p) (fun q => g.state q i)
      (reaction p.1 (g.state p) i - speed i*X g (fun q => g.state q i) p) := by
  have hx {a : ℝ} {i : Fin 10}
      (h : Along p (side g p) (fun q => g.state q i) a) :
      X g (fun q => g.state q i) p = a :=
    (spatial ((s.component hp i).differentiableAt (by simp)) g).unique h
  rw [s.reaction_eq hp]
  fin_cases i
  · simpa [speed] using! s.Tm hp
  · simpa [speed] using! s.Tφ hp
  · erw [hx (i := 2) ((s.Xw hp).add (s.Xy hp))]
    apply ((s.Tw hp).add (s.Ty hp)).eq
    simp [pack,speed]
    ring
  · erw [hx (i := 3) ((s.Xw hp).sub (s.Xy hp))]
    apply ((s.Tw hp).sub (s.Ty hp)).eq
    simp [pack,speed]
    ring
  · erw [hx (i := 4) ((s.Xu hp).add (s.Xz hp))]
    apply ((s.Tu hp).add (s.Tz hp)).eq
    simp [pack,speed]
    ring
  · erw [hx (i := 5) ((s.Xu hp).sub (s.Xz hp))]
    apply ((s.Tu hp).sub (s.Tz hp)).eq
    simp [pack,speed]
    ring
  · simpa [speed] using! s.TF hp
  · simpa [speed] using! s.TA hp
  · simpa [speed] using! s.TG hp
  · simpa [speed] using! s.TH hp

end Development

def radius (p : Point) : Point := (exp (-p.1),p.2)

theorem radius_smooth : ContDiff ℝ ∞ radius := by unfold radius; fun_prop

theorem radius_pos (p : Point) : 0 < (radius p).1 := exp_pos _

def plane (g : Metric) := g.state ∘ radius

def gradient (g : Metric) (p : Point) : Cell := fun i => ang (fun q => g.state q i) (radius p)

namespace Development
variable (s : Cylinder g)
include s

theorem smooth : ContDiff ℝ ∞ (plane g) := by
  refine contDiff_iff_contDiffAt.mpr fun p => contDiffAt_pi.mpr fun i => ?_
  exact (s.component (radius_pos p) i).comp p radius_smooth.contDiffAt

theorem gradient_smooth : ContDiff ℝ ∞ (gradient g) := by
  refine contDiff_iff_contDiffAt.mpr fun p => contDiffAt_pi.mpr fun i => ?_
  exact (((s.component (radius_pos p) i).fderiv_right (by simp)).clm_apply
    contDiffAt_const).comp p radius_smooth.contDiffAt

theorem flow {a b t : ℝ} {T θ : ℝ → ℝ} (ht : HasDerivAt T a t) (hx : HasDerivAt θ b t)
    (i : Fin 10) :
    let q := (T t,θ t)
    HasDerivAt (fun s => plane g (T s,θ s) i)
      (a*reaction (exp (-T t)) (plane g q) i +
        (b-a*exp (-T t)*speed i*plane g q 0)*gradient g q i) t := by
  let p := radius (T t,θ t)
  have hp : 0 < p.1 := radius_pos _
  have hs := (s.component hp i).differentiableAt (by simp)
  have hd := (temporal hs).unique (s.diagonal hp i)
  convert! motion hs ht.neg.exp hx rfl using 1
  change a*reaction p.1 (g.state p) i + (b-a*p.1*speed i*g.m p)*ang (fun q => g.state q i) p =
    p.1*(-a)*rad (fun q => g.state q i) p + b*ang (fun q => g.state q i) p
  unfold X at hd
  linear_combination -a*hd

def solution (A : ℝ) : Solution A where
  field := plane g
  grad := gradient g
  cont := s.smooth.continuous.continuousOn
  cont_grad := s.gradient_smooth.continuous.continuousOn
  flow _ := s.flow

theorem global {A : ℝ} {b : ℝ → Cell} (he : ∀ x, g.state (exp (-A),x) = b x) :
    Global (s.solution A) b :=
  ⟨he,fun p _ => s.positive (radius_pos p),fun t _ => s.periodic (exp_pos (-t)),s.smooth.contDiffOn⟩

end Development

end
end Tidal.Weaver
