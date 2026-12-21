import Tidal.Island.Normal
import Tidal.Horizon.End

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
open Endpoint Strip
variable {q : ℝ}
def Causal (g : World) (A : ℝ) (a : ℝ → ℝ) :=
  ∀ t ≥ A, ∃ v, HasDerivAt a v t ∧ |v| ≤ AreaWave.a g.v (t,a t)

def height (g : World) (a : ℝ → ℝ) (t : ℝ) := g.f (t,a t)
def length (g : World) (a : ℝ → ℝ) (t : ℝ) := √(exp (height g a t))
def scan (g : World) (a : ℝ → ℝ) (t : ℝ) := reading g t (a t)

theorem destination (hg : Solution P g) (ha : Causal g A a) (hx : Mosaic.Refuge A J g (a A)) :
    ∃ L q, Tendsto a atTop (𝓝 L) ∧ q ∈ J ∧ 1 < q ∧
      Tendsto (scan g a) atTop (𝓝 (settled (2*q))) := by
  obtain ⟨z,ρ,C,W,hm,hs,h₀⟩ := hx
  have hz : Zone g A (a A) z ρ C J W := ⟨hm,hs,h₀⟩
  have hc (t) (ht : A ≤ t) : ContinuousAt a t := (ha _ ht).choose_spec.1.continuousAt
  obtain ⟨L,hL,he⟩ := Horizon.destination (Horizon.exponential hm.positive) hc
    (fun t ht hh => by
      obtain ⟨v,hv,hb⟩ := ha t ht
      exact ⟨v,hv,hb.trans (hz.speed_bound hg ht hh)⟩)
  obtain ⟨Q,N,b₀,hq,hj⟩ := hm.final
  have hi := (he A le_rfl).1
  rw [abs_sub_comm] at hi
  have hl := abs_le.mp (hz.inside (y := L) (hi.trans (by linarith [abs_nonneg (L-a A)])))
  refine ⟨L,Q (L-z),hL,hj _ hl,hq.ordered _ hl,?_⟩
  apply ((probe_limit (hq.limit _ hl)).comp
    (tendsto_id.prodMk (hL.sub_const z))).congr'
  filter_upwards [eventually_ge_atTop A] with t ht using (hz.sample_eq hg ht (he t ht).2).symm

theorem variation (hg : Solution P g) (ha : Causal g A a) (ht : A ≤ t) :
    HasDerivAt (height g a) (deriv (height g a) t) t ∧
      |deriv (height g a) t-(scan g a t).1 0| ≤ |(scan g a t).1 2| := by
  obtain ⟨v,hv,hh⟩ := ha _ ht
  have hi := hg.first.smooth.differentiable (by simp) (t,a t)
  have hd : HasDerivAt (height g a) _ t := along_curve hi
    (AreaWave.at_time hg.first.smooth.contDiffAt (hg.height (t,a t))) (Weaver.angular hi) rfl hv
  rw [hd.deriv]
  refine ⟨hd,?_⟩
  rw [hg.tilt]
  change |AreaWave.w g.v (t,a t)+v*(AreaWave.y g.v (t,a t)/AreaWave.a g.v (t,a t))-
    AreaWave.w g.v (t,a t)| ≤ |AreaWave.y g.v (t,a t)|
  rw [add_sub_cancel_left,abs_mul,abs_div,abs_of_pos (AreaWave.a_pos ..)]
  exact (mul_le_mul_of_nonneg_right hh (div_nonneg (abs_nonneg _) (AreaWave.a_pos ..).le)).trans_eq
    (mul_div_cancel₀ _ (AreaWave.a_pos ..).ne')

theorem length_rate (hg : Solution P g) (ha : Causal g A a)
    (ht : Tendsto (scan g a) atTop (𝓝 (settled (2*q)))) :
    Tendsto (deriv (height g a)) atTop (𝓝 (2*q)) := by
  have hw : Tendsto (fun t => (scan g a t).1 0) atTop (𝓝 (2*q)) :=
    by simpa [settled,rest] using (tendsto_pi_nhds.mp ht.fst_nhds) 0
  have hy : Tendsto (fun t => (scan g a t).1 2) atTop (𝓝 0) := by
    simpa [settled,rest] using (tendsto_pi_nhds.mp ht.fst_nhds) 2
  have he := squeeze_zero_norm' (f := fun t => deriv (height g a) t-(scan g a t).1 0)
    ((eventually_ge_atTop A).mono fun _ h => (variation hg ha h).2)
    (show Tendsto (fun t => |(scan g a t).1 2|) atTop (𝓝 0) by simpa using hy.abs)
  simpa using (he.add hw)

end
end Tidal.Island
