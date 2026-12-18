import Tidal.Frame.Angle

open Set Filter Topology Real
namespace Tidal.Frame
noncomputable section
open Turn
open scoped Classical

/-! The rate jet really is differentiated along the exact orbit
and in the spatial direction. A dot follows any differentiable
curve in the two-dimensional quotient. -/

def pose (o : Orbit) (t θ : ℝ) : Polar :=
  ⟨o.n t,o.h t,√(o.φ t),o.p t,o.j t,o.R t*cosh (o.s t),tilt (o.s t) θ,spin (o.s t) θ⟩

structure Differentiates (r : ℝ → Polar) (f : Polar) (t : ℝ) : Prop where
  n : HasDerivAt (fun u => (r u).n) f.n t
  H : HasDerivAt (fun u => (r u).H) f.H t
  D : HasDerivAt (fun u => (r u).D) f.D t
  P : HasDerivAt (fun u => (r u).P) f.P t
  J : HasDerivAt (fun u => (r u).J) f.J t
  C : HasDerivAt (fun u => (r u).C) f.C t
  h : HasDerivAt (fun u => (r u).h) f.h t
  ζ : HasDerivAt (fun u => (r u).ζ) f.ζ t

variable {o : Orbit} {t : ℝ}

theorem pose_valid (ht : o.a ≤ t) (θ : ℝ) : (pose o t θ).valid := by
  refine ⟨o.npos ht,?_,angle_unit _ _⟩
  change 4*o.n t*(o.h t-o.n t) = o.e t + (√(o.φ t))^2
  rw [sq_sqrt (o.φpos ht).le,o.constraint ht]

theorem bend_eq (o : Orbit) (t θ : ℝ) :
    (pose o t θ).bend = o.R t / cone (o.s t) θ := by
  rw [show o.R t/cone (o.s t) θ = o.R t*(1/cone (o.s t) θ) by ring,cone_inverse]
  simp only [Polar.bend,pose,Orbit.j]
  ring

theorem twist_deriv (ht : o.a ≤ t) :
    HasDerivAt (fun u => √(o.φ u)) (√(o.φ t)*(2*o.n t-o.h t)) t := by
  have hp := o.φpos ht
  have hd := (o.flow _ ht).hφ
  have he := hd.sqrt hp.ne'
  have hu := sqrt_pos.mpr hp
  convert he using 1
  rw [eq_div_iff (by positivity)]
  change _ = (4*o.n t-2*o.h t)*o.φ t
  linear_combination (4*o.n t-2*o.h t)*sq_sqrt hp.le

theorem temporal (ht : o.a ≤ t) (θ : ℝ) :
    Differentiates (fun u => pose o u θ) (pose o t θ).flow t := by
  have he := o.flow t ht
  have hc := hasDerivAt_const t θ
  constructor
  · simpa [Polar.flow,pose,sq_sqrt (o.φpos ht).le] using he.hn
  · exact o.dh ht
  · exact twist_deriv ht
  · convert! he.hp using 1
    simp only [Polar.flow,pose,Orbit.j]
    ring
  · convert he.hR.mul he.hs.sinh using 1
    all_goals first | rfl | (simp only [Polar.flow,pose,Orbit.j]; ring)
  · convert he.hR.mul he.hs.cosh using 1
    all_goals first | rfl | (simp only [Polar.flow,pose,Orbit.j]; ring)
  · simpa [Polar.flow,pose] using dtilt he.hs hc
  · simpa [Polar.flow,pose,mul_assoc,mul_comm,mul_left_comm] using dspin he.hs hc

def line (o : Orbit) (t θ u : ℝ) := θ + o.R t*u

theorem dline (o : Orbit) (t θ : ℝ) : HasDerivAt (line o t θ) (o.R t) 0 := by
  unfold line
  simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul (o.R t)).const_add θ

theorem across (o : Orbit) (t θ : ℝ) :
    Differentiates (fun u => pose o t (line o t θ u)) (pose o t θ).turn 0 := by
  have hh := dline o t θ
  have hs := hasDerivAt_const (0:ℝ) (o.s t)
  constructor
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · convert! dtilt hs hh using 1
    rw [Polar.turn,bend_eq]
    simp only [line,mul_zero,add_zero,zero_mul,zero_add,pose]
    ring
  · convert! dspin hs hh using 1
    rw [Polar.turn,bend_eq]
    simp only [line,mul_zero,add_zero,neg_zero,zero_mul,zero_sub,pose]
    ring

open Axis

theorem scaled {L f : ℝ → ℝ} {m v : ℝ} (hf : HasDerivAt f v t)
    (hl : HasDerivAt L (m*L t) t) (hp : 0 < L t) :
    HasDerivAt (fun u => f u/L u) ((v-m*f t)/L t) t := by
  convert! hf.div hl hp.ne' using 1
  field_simp

theorem gamma_diff (r f : Polar) (m : ℝ) (i j k : Axis) :
    gamma (r.diff f m) i j k = gamma (r.diff f 0) i j k - m*gamma r.rates i j k := by
  cases i <;> cases j <;> cases k <;> simp [gamma,tr,Polar.diff,Polar.rates] <;> ring

theorem Differentiates.raw {r : ℝ → Polar} {f : Polar} (hr : Differentiates r f t)
    (i j k : Axis) : HasDerivAt (fun u => gamma (r u).rates i j k)
      (gamma ((r t).diff f 0) i j k) t := by
  have hw := (hr.P.mul hr.h).neg.div_const (2:ℝ)
  have hv := (hr.J.mul hr.h).neg.div_const (2:ℝ)
  have hg := (hr.J.mul hr.ζ).neg.div_const (2:ℝ)
  have hz := (hr.P.mul hr.ζ).div_const (2:ℝ)
  have hp := hr.D.div_const (2:ℝ)
  have ha := (hr.J.mul hr.ζ).div_const (2:ℝ)
  have hh := hr.n.sub (hr.H.add hw)
  have hu := (hr.n.add hw).neg
  have h0 := hasDerivAt_const t (0:ℝ)
  cases i <;> cases j <;> cases k <;>
    simp only [gamma,Polar.diff,Polar.rates,tr,zero_mul,sub_zero,neg_mul] <;>
    first | exact h0 | exact ha | exact hv | exact hv.neg | exact hp | exact hp.neg |
      exact hw | exact hw.neg | exact hg | exact hg.neg | exact hz | exact hz.neg |
      exact hh | exact hu

theorem Differentiates.connection {r : ℝ → Polar} {f : Polar} (hr : Differentiates r f t)
    {L : ℝ → ℝ} {m : ℝ} (hl : HasDerivAt L (m*L t) t) (hp : 0 < L t) (i j k : Axis) :
    HasDerivAt (fun u => gamma (r u).rates i j k / L u)
      (gamma ((r t).diff f m) i j k / L t) t := by
  rw [gamma_diff]
  exact scaled (hr.raw i j k) hl hp

end
end Tidal.Frame
