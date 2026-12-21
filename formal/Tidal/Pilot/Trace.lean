import Tidal.Pilot.System
import Tidal.Liouville.Fiber

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
variable {m : Charge}
variable {h : Form} {p₀ : Plane} {γ : ℝ → Plane} {f : ℝ → ℝ} {u v b : ℝ}
namespace Form

def shell (h : Form) (t : ℝ) (p : Point) := h.ham (t,p.1) p.2

variable (hv : Valid P h)
include hv

theorem shell_smooth (t : ℝ) : ContDiff ℝ ∞ (h.shell t) :=
  (smooth_ham hv).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)

theorem dx (t : ℝ) : Weaver.rad (h.shell t) = fun q => h.slope (t,q.1) q.2 := by
  funext q
  exact (Weaver.radial ((shell_smooth hv t).differentiable (by simp) q)).unique
    (angular_deriv hv t q.1 q.2)

theorem dp (t : ℝ) : ang (h.shell t) = fun q => h.angle (t,q.1) q.2 := by
  funext q
  exact (Weaver.angular ((shell_smooth hv t).differentiable (by simp) q)).unique
    (momentum hv (t,q.1) q.2)

def crossTerm (h : Form) (t x ρ : ℝ) := Weaver.rad (ang (h.shell t)) (x,ρ)

theorem angle_rate (t x ρ : ℝ) :
    HasDerivAt (fun y => h.angle (t,y) ρ) (h.crossTerm t x ρ) x := by
  have he := Weaver.radial ((Evolve.diff_smooth (shell_smooth hv t) (0,1)).differentiable
    (by simp) (x,ρ))
  unfold crossTerm
  rw [dp hv]
  rw [show Weaver.diff (0,1) (h.shell t) = _ from dp hv _] at he
  exact he

theorem force_rate (t x ρ : ℝ) :
    HasDerivAt (h.force (t,x)) (-h.crossTerm t x ρ) ρ := by
  have he := Weaver.angular ((Evolve.diff_smooth (shell_smooth hv t) (1,0)).differentiable
    (by simp) (x,ρ))
  unfold crossTerm Weaver.rad ang
  rw [Weaver.mixed ((shell_smooth hv t).contDiffAt (x := (x,ρ))) (1,0) (0,1),
    show Weaver.diff (1,0) (h.shell t) = _ from dx hv t]
  rw [show Weaver.diff (1,0) (h.shell t) = _ from dx hv _] at he
  exact he.neg.sub_const _

end Form

open Form Liouville
abbrev Tangent := Phase →L[ℝ] Phase
def vertical := ContinuousLinearMap.inr ℝ ℝ Plane
def forget := ContinuousLinearMap.snd ℝ ℝ Plane
def block (J : Tangent) : Vertical := forget.comp (J.comp vertical)

theorem divergence (hv : Valid P h) (p : Phase) :
    (mat (block (fderiv ℝ h.field p))).trace = 0 := by
  let y := p.2
  have hd := ((smooth hv (k := 1)).differentiable one_ne_zero p).hasFDerivAt
  have he (i : Fin 2) : mat (block (fderiv ℝ h.field p)) i i =
      ![h.crossTerm p.1 (y 0) (y 1),-h.crossTerm p.1 (y 0) (y 1)] i := by
    have hu : HasDerivAt (fun s => (p.1,Function.update y i s))
        (vertical (Pi.single i 1)) (y i) :=
      (hasDerivAt_const (y i) p.1).prodMk (hasDerivAt_update y i (y i))
    have hs : (p.1,Function.update y i (y i)) = p := by simp [y]
    have hw := hd.comp_hasDerivAt_of_eq (y i) hu hs.symm
    have ha := hasDerivAt_pi.mp (forget.hasFDerivAt.comp_hasDerivAt (y i) hw) i
    apply ha.unique
    fin_cases i
    · simpa [forget,field,drive,pair,Function.comp_def] using! angle_rate hv p.1 (y 0) (y 1)
    · simpa [forget,field,drive,pair,Function.comp_def] using! force_rate hv p.1 (y 0) (y 1)
  simp [Matrix.trace,Matrix.diag,he,Fin.sum_univ_succ]

end
end Tidal.Pilot
