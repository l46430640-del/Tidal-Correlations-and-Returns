import Tidal.Vacuum.Match
import Tidal.Domain.Along

open Set Filter Topology Real
namespace Tidal.Vacuum
noncomputable section
open Tidal.Frame Tidal.Domain Tidal.Weaver
open scoped Classical ContDiff

/-! Both connection derivatives transform with the same factor.
The time derivative at launch needs only the future of the parameter
interval (the past of the spacetime). -/

open Turn
variable {g : Weaver.Metric} {o : Orbit} {c t x : ℝ}

def Local (g : Weaver.Metric) (o : Orbit) (c t x : ℝ) :=
  ∀ᶠ q : Point in 𝓝 (t,x), o.a ≤ q.1 → Match g o c q.1 q.2

theorem from_patch {A : ℝ} {θ : ℝ → ℝ} (s : Cylinder g)
    (h : patch (s.solution A) o c θ) (ht : o.a ≤ t) :
    Local g o c t (θ t) := by
  filter_upwards [h t ht] with q hq hu
  unfold Match site
  rw [← o.area_eq hu]
  exact hq hu

theorem derivative_transfer {v : Point} {b a d : ℝ} {f : Rates} {γ k : ℝ → ℝ}
    (hm : Match g o c t x) (s : Cylinder g) (ht : o.a ≤ t)
    (hf : Slope g (site o t x) v f b)
    (hl : Along (site o t x) v (N g) (b*N g (site o t x)))
    (i j r : Axis) (hγ : HasDerivAt γ (o.n t) a) (h₀ : γ a = 0)
    (hk : HasDerivAt k (d/lapse o t x) a)
    (he : ∀ᶠ u in 𝓝 a, a ≤ u →
      let p := Weaver.line (site o t x) v (γ u)
      gamma (rates g p) i j r/N g p = k u) :
    d = (o.n t)^2*gamma f i j r := by
  have hn := o.npos ht
  have hp := Npos g (show 0 < (site o t x).1 from o.rpos ht)
  let k' (u : ℝ) :=
    let q := Weaver.line (site o t x) v u
    gamma (rates g q) i j r/N g q
  have h₁ : HasDerivAt k' (gamma f i j r/N g (site o t x)) (γ a) := by
    rw [h₀]
    apply ((hf.connection i j r).div hl hp.ne').eq
    field_simp
    ring
  have h₂ : HasDerivWithinAt (k' ∘ γ) (d/lapse o t x) (Ici a) a :=
    hk.hasDerivWithinAt.congr_of_eventuallyEq
      (by filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hg using hu hg)
      (he.self_of_nhds le_rfl)
  have e := (h₂.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
    ((h₁.comp a hγ).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a))
  rw [← hm.lapse_eq s ht] at e
  field_simp at e
  linarith only [e]

namespace Local
variable (h : Local g o c t x) (s : Cylinder g) (ht : o.a ≤ t)
include h ht

theorem point : Match g o c t x := Filter.Eventually.self_of_nhds h ht

include s

theorem time_eq (i j k : Axis) :
    gamma (pose o t x).jet.t i j k = (o.n t)^2*gamma (jet g (site o t x)).t i j k := by
  have hr := o.rpos ht
  have hp : 0 < (site o t x).1 := hr
  let γ := fun u => (o.R t-o.R u)/o.R t
  have hd : HasDerivAt γ (o.n t) t := by
    convert! (((o.flow t ht).hR.const_sub (o.R t)).div_const (o.R t)) using 1
    field_simp
  refine derivative_transfer (h.point ht) s ht (time_slope s hp) (TN s hp) i j k hd
    (by simp [γ]) (time_connection ht x i j k) ?_
  have hc : ContinuousAt (fun u => (u,x)) t := by fun_prop
  filter_upwards [hc.eventually h] with u hu htu
  have he : Weaver.line (site o t x) (time (site o t x)) (γ u) = site o u x := by
    simp only [Weaver.line,time,site,γ,mul_zero,add_zero,Prod.mk.injEq,and_true]
    field_simp
    ring
  rw [he]
  exact (hu (ht.trans htu)).coeff s (ht.trans htu) i j k

theorem space_eq (i j k : Axis) :
    gamma (pose o t x).jet.b i j k = (o.n t)^2*gamma (jet g (site o t x)).b i j k := by
  have hp : 0 < (site o t x).1 := o.rpos ht
  have hd : HasDerivAt (fun u => u*o.n t) (o.n t) 0 := by
    simpa using! (hasDerivAt_id' (0:ℝ)).mul_const (o.n t)
  refine derivative_transfer (h.point ht) s ht (side_slope s hp) (XN s hp) i j k hd
    (zero_mul _) (space_connection ht x i j k) ?_
  have hc : ContinuousAt (fun u => (t,Frame.line o t x u)) 0 := by unfold Frame.line; fun_prop
  have he : (t,Frame.line o t x 0) = (t,x) := by simp [Frame.line]
  unfold Local at h
  have hh := h
  rw [← he] at hh
  filter_upwards [hc.eventually hh] with u hu _
  have hi : Weaver.line (site o t x) (side g (site o t x)) (u*o.n t) =
      site o t (Frame.line o t x u) := by
    simp only [Weaver.line,side,(point h ht).density]
    simp only [site,Frame.line,mul_zero,add_zero,Prod.mk.injEq,true_and,add_right_inj]
    have := o.npos ht
    field_simp
  rw [hi]
  exact (hu ht).coeff s ht i j k

theorem derivative_eq (i j k l : Axis) :
    derivative (pose o t x).jet i j k l =
      (o.n t)^2*derivative (jet g (site o t x)) i j k l := by
  cases i with
  | O => exact h.time_eq s ht j k l
  | B => exact h.space_eq s ht j k l
  | _ => simp [Frame.derivative]

theorem curvature_eq (i j k l : Axis) :
    curvature (pose o t x).jet i j k l =
      (o.n t)^2*curvature (jet g (site o t x)) i j k l := by
  have he (a b d : Axis) : gamma (pose o t x).jet.u a b d =
      o.n t*gamma (jet g (site o t x)).u a b d := (h.point ht).gamma_eq s ht a b d
  simp only [curvature,contract,← torsion,h.derivative_eq s ht,he]
  ring

theorem physical (i j k l : Axis) :
    Frame.riemann o c t x i j k l/lapse o t x^2 =
    riemann g (site o t x) i j k l/N g (site o t x)^2 := by
  have := o.npos ht
  rw [Frame.riemann_eq ht,riemann_eq s (show 0 < (site o t x).1 from o.rpos ht),
    h.curvature_eq s ht,← (h.point ht).lapse_eq s ht]
  field_simp

end Local

end
end Tidal.Vacuum
