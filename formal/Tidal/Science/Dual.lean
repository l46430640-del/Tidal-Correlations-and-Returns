import Tidal.Science.Background
import Tidal.Dual.Exchange
import Tidal.Dual.Circle
import Tidal.Dual.Wave
import Tidal.Symmetry.Units

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Recover the radial dual map using the two orbit coefficients
of the spacetime, with arbitrary nonzero twist magnitude. -/

open Vacuum Symmetry
namespace Family
variable {δ d C σ l c K t : ℝ} {u : Flux.Base} {D : Set ℝ}
  (p : Family δ d C σ l c u D)

theorem polarization (hk : 0 < K) (ht : (p.f 0).o.a ≤ t) (x a b : ℝ) :
    let o := (p.f 0).o
    let g := withTwist (p.world 0).g K
    let q := site o t x
    let v := field g a b q
    let n := o.R t * Bx g q/N g q
    let D := K*N g q*√(g.Y q)/o.R t^2
    Frame.inner v v = g.Y q*(a+g.A q*b)^2 + (o.R t)^2/g.Y q*b^2 ∧
    n = o.n t ∧ n^2*D^2 = o.φ t ∧
    g.Y q = Dual.Y (o.s t) x ∧
    g.A q = (c-2*o.h o.a)+2*o.h t-o.p t*cos x := by
  let o := (p.f 0).o
  let q := site o t x
  let g := (p.world 0).g
  have h := p.wave ht x
  have hn := normalized g hk q (o.rpos ht)
  have hu : (withTwist g K).Y q = Vacuum.U (withTwist g K) q ^ 2 := by
    rw [Weaver.Metric.Y,two_mul,exp_add,sq]
    rfl
  have hv : Vacuum.V (withTwist g K) q ^ 2 = q.1^2 / (withTwist g K).Y q := by
    rw [hu,Vacuum.V,Vacuum.U,exp_neg,mul_pow,inv_pow,div_eq_mul_inv]
  have hd : o.R t*Bx (withTwist g K) q/N (withTwist g K) q = o.n t :=
    hn.1.trans (by rw [h.2.2.1,one_div_one_div])
  refine ⟨?_,hd,?_,?_,h.2.1⟩
  · rw [orbit_norm,mul_pow,mul_pow (Vacuum.V ..),hv,← hu]
    rfl
  · rw [hd,hu,sqrt_sq (Upos ..).le]
    change o.n t^2*(K*N (withTwist g K) q*Vacuum.U (withTwist g K) q/q.1^2)^2 = _
    rw [hn.2,← h.2.2.2.1,Weaver.Metric.φ,h.2.2.1]
    rw [div_div_eq_mul_div,div_one,mul_pow,mul_comm]
  change g.Y q = 1/Frame.cone (o.s t) x
  rw [← show 1/g.Y q = Frame.cone (o.s t) x from h.1,one_div_one_div]

theorem exchange (K : ℝ) :
    let o := (p.f 0).o
    let g := withTwist (p.world 0).g K
    Dual.Exchange o (fun t x => g.A (site o t x)) := by
  apply (Dual.reconstruct _ c).of_agree
  · intro t ht x
    exact congrFun ((p.unperturbed ht x).point ht) 7
  intro t ht x
  let o := (p.f 0).o
  have hr := (p.world 0).regular.A.smooth (p := site o t x) (o.rpos ht)
  exact (hr.differentiableAt (by simp)).comp t
    ((o.flow t ht).hR.differentiableAt.prodMk (differentiableAt_const x))

end Family

end
end Tidal.Letter
