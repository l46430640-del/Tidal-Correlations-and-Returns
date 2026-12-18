import Tidal.Stability.Principle

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! A diagonal first-order system, with time-dependent speeds
and sources. Use the speed of the perturbed solution at the
point of contact. Only the reference gradient remains. -/

abbrev Vec (ι : Type) := ι → ℝ
abbrev Basis (ι : Type) := ℝ × Vec ι

structure System (ι : Type) [Fintype ι] where
  V : Basis ι → Vec ι
  F : Basis ι → Vec ι
  velocity : ContDiff ℝ ∞ V
  force : ContDiff ℝ ∞ F

variable {ι : Type} [Fintype ι] {A B P : ℝ}

def D (v : Point) (f : Point → Vec ι) (p : Point) : Vec ι :=
  fun i => Weaver.diff v (fun q => f q i) p

abbrev T := @D ι (1,0)
abbrev X := @D ι (0,1)

def data (f : Point → Vec ι) (p : Point) : Basis ι := (p.1, f p)

structure Sol (E : System ι) (P : ℝ) (f : Point → Vec ι) : Prop where
  smooth : ContDiff ℝ ∞ f
  period : ∀ t, Function.Periodic (fun y => f (t,y)) P
  flow : ∀ p, T f p = E.F (data f p) - E.V (data f p)*X f p

variable {E : System ι} {f g : Point → Vec ι}

theorem smooth_D (hf : ContDiff ℝ ∞ f) (v : Point) : ContDiff ℝ ∞ (D v f) := by
  apply contDiff_pi.mpr
  intro i
  exact ((contDiff_pi.mp hf i).fderiv_right (by simp)).clm_apply contDiff_const

theorem direction (hf : Sol E P f) (v p : Point) :
    D v f p = v.1 • E.F (data f p) +
      (v.2 • X f p - v.1 • (E.V (data f p)*X f p)) := by
  have he : D v f p = v.1 • T f p + v.2 • X f p := by
    funext i
    conv_lhs =>
      rw [show v = v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) by simp]
    simp only [D,T,X,Weaver.diff,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  rw [he,hf.flow,smul_sub]
  abel

def source (E : System ι) (u : Basis ι × Vec ι) := E.F u.1 - E.V u.1*u.2

theorem smooth_source (E : System ι) : ContDiff ℝ 1 (source E) :=
  ((E.force.comp contDiff_fst).sub ((E.velocity.comp contDiff_fst).mul contDiff_snd)).of_le (by simp)

def line (p : Point) (b u : ℝ) := p.2 + (u-p.1)*b

theorem frozen (hf : Sol E P f) (p : Point) (i : ι) (b : ℝ) :
    HasDerivAt (fun s => f (s,line p b s) i)
      (E.F (data f p) i + (b-E.V (data f p) i)*X f p i) p.1 := by
  have hh : HasDerivAt (line p b) b p.1 :=
    ((((hasDerivAt_id' p.1).sub_const p.1).mul_const b).const_add p.2).congr_deriv (one_mul _)
  have h := Weaver.motion (p := p) ((contDiff_pi.mp hf.smooth i).differentiable (by simp) p)
    (hasDerivAt_id' p.1) hh (by simp [line])
  change HasDerivAt _ (1*T f p i + b*X f p i) _ at h
  rw [hf.flow] at h
  apply h.congr_deriv
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

end
end Tidal.Stability
