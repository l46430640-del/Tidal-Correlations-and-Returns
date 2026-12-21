import Tidal.Reduced.Escort
import Tidal.Regularity.Particle
import Tidal.Regularity.Limits

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Reduced
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {g G : World} {A B a b s t x y z P P' r v θ κ c : ℝ}
  {d e : Collar.Piece} {p : Point} {o : Turn.Orbit} {τ σ R V : ℝ → ℝ}
open Horizon
open Pilot
variable {m : Charge} {α β : ℝ → Plane} {D D' : Pilot.System P} {w : ℝ} {p₀ : Plane}
open Regularity
variable {K ε : ℝ} {μ : Plane}
abbrev Phase := Plane × ℝ × Values Index
abbrev Argument := Jet (Stability.Levels Index)

def charge (K : ℝ) (μ : Plane) : Charge := ⟨K,μ 0,μ 1⟩

def mass (K : ℝ) (z : Phase) : ℝ :=
  let v := z.2.2.2
  let T := z.2.2.1.1
  let W := exp (-T)*exp ((six v 1 + log 2)/2)/K
  √((W*exp (-T-height v/2))^2+(W*(z.1 0*exp (-(T+height v))))^2+
    (W*(z.1 1-z.1 0*shear v))^2+(speed v*z.2.1)^2)

def field (K : ℝ) (z : Phase) : ℝ :=
  let v := z.2.2.2
  exp (-z.2.2.1.1-six v 0)*exp (2*((six v 1 + log 2)/2))/K*(z.1 1-z.1 0*shear v)

theorem smooth_mass (hK : 0 < K) : ContDiff ℝ ∞ (mass K) := by
  unfold mass
  apply ContDiff.sqrt
  · unfold speed height shear six; fun_prop
  · intro p
    exact ne_of_gt (by positivity)

def base (z : Argument) : Values (Stability.Levels Index) := ((z.2.1,z.2.2.1 0),z.2.2.2)
def datum (z : Argument) : Phase := (z.1,z.2.2.1 1,old (base z))
def motion (z : Argument) : Phase := (0,0,Regularity.velocity system (0,1) (base z))
def path (K : ℝ) (z : Argument) : Plane :=
  pair (fderiv ℝ (mass K) (datum z) (0,1,0))
    (-fderiv ℝ (mass K) (datum z) (motion z)-field K (datum z))

theorem smooth_path (hK : 0 < K) : ContDiff ℝ ∞ (path K) := by
  have hb : ContDiff ℝ ∞ base := by unfold base; fun_prop
  have ho : ContDiff ℝ ∞ (old (ι := Index)) :=
    contDiff_fst.prodMk ((Stability.smooth_layer _).comp contDiff_snd)
  have hd : ContDiff ℝ ∞ datum :=
    contDiff_fst.prodMk (ContDiff.prodMk (by fun_prop) (ho.comp hb))
  have hm : ContDiff ℝ ∞ motion :=
    contDiff_const.prodMk (contDiff_const.prodMk ((smooth_velocity _ _).comp hb))
  have hf : ContDiff ℝ ∞ (field K) := by unfold field shear six; fun_prop
  have hp := ((smooth_mass hK).fderiv_right (m := ∞) (by simp)).comp hd
  apply contDiff_pi.mpr; intro i
  fin_cases i
  · exact hp.clm_apply contDiff_const
  · exact (hp.clm_apply hm).neg.sub (hf.comp hd)

theorem path_eq (h : Solution P g) (hK : 0 < K) (μ p : Plane) (t : ℝ) :
    path K (μ,t,p,lift (full g) (t,p 0)) = (metric g (charge K μ)).drive t p := by
  have hd := (smooth_mass hK).differentiable (by simp)
  have hv := valid h (show 0 < (charge K μ).twist from hK)
  have hs : ContDiff ℝ ∞ (view (full g)) := contDiff_id.prodMk (sol h).smooth
  have h₀ := (((hs.differentiable (by simp) (t,p 0)).hasFDerivAt).comp_hasDerivAt (p 0)
    ((hasDerivAt_const (p 0) t).prodMk (hasDerivAt_id' (p 0))))
  rw [vel (sol h)] at h₀
  have h₁ := (hd (μ,p 1,view (full g) (t,p 0))).hasFDerivAt.comp_hasDerivAt (p 1)
    ((hasDerivAt_const (p 1) μ).prodMk ((hasDerivAt_id' (p 1)).prodMk
      (hasDerivAt_const (p 1) (view (full g) (t,p 0)))))
  have h₂ := (hd (μ,p 1,view (full g) (t,p 0))).hasFDerivAt.comp_hasDerivAt (p 0)
    ((hasDerivAt_const (p 0) μ).prodMk ((hasDerivAt_const (p 0) (p 1)).prodMk h₀))
  apply congrArg₂ pair
  · exact h₁.unique (Form.momentum hv (t,p 0) (p 1))
  · exact congrArg (fun d => -d-(metric g (charge K μ)).push (t,p 0))
      (h₂.unique (Form.angular_deriv hv t (p 0) (p 1)))

def rider (h : Solution P g) (hp : 0 < P) (hK : 0 < K) (A : ℝ) (p : Launch) :=
  track h hp (show 0 < (charge K p.1).twist from hK) A p.2

theorem rides (h : Solution P g) (hp : 0 < P) (hK : 0 < K) (A B : ℝ) (p : Launch) :
    Orbit (path K) (lift (full g)) A B p (rider h hp hK A p) := by
  refine ⟨launch ..,fun t ht => ?_⟩
  rw [path_eq h hK]
  exact track_flies h hp (show 0 < (charge K p.1).twist from hK) B p.2 t ht

/-- Compact launch sets include the two Killing momenta.
Every regular slab needs only one spatial derivative. -/
theorem compact_flow (h : Solution P g) (hp : 0 < P) (hK : 0 < K) (A B : ℝ)
    {S : Set Launch} (hS : IsCompact S) (hε : 0 < ε) :
    ∃ e > (0 : ℝ), ∀ {G}, ∀ H : Solution P G, Close 1 B e (full G) (full g) →
      ∀ p ∈ S, ∀ t ∈ Icc A B, ‖rider H hp hK A p t-rider h hp hK A p t‖ < ε := by
  obtain ⟨b,hb,h₀⟩ := orbit_compact (smooth_path hK)
    (Stability.prolong (sol h) (0,1)).smooth (rides h hp hK A B) hS hε
  obtain ⟨e,he,h₁⟩ := tolerance hp (sol h) 1 B (B-A) hb
  refine ⟨e,he,fun {G} H hh p hx => h₀ p hx _ ?_ _ (rides H hp hK A B p)⟩
  intro t ht x
  have hu := h₁ _ (sol H) hh t (abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2]))
  exact ((lift_iff (sol H) (sol h) (k := 0)).mpr hu).norm hb.le x

end
end Tidal.Reduced
