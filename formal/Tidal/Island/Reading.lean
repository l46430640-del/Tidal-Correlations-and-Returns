import Tidal.Island.Cone
import Mathlib.Analysis.Calculus.Deriv.Shift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Island
noncomputable section
open scoped NNReal

open Real LocalWave Weaver Quadrature
open scoped ContDiff ENat
variable {A B x y z t v C ρ P : ℝ} {W : Wave} {J K : Set ℝ}
  {g : World} {a : ℝ → ℝ} {u b : Values} {p : Point}
open Endpoint Strip

def waves (g : World) (t x : ℝ) : Fin 4 → ℝ :=
  ![AreaWave.w g.v (t,x),AreaWave.u g.v (t,x),AreaWave.y g.v (t,x),AreaWave.z g.v (t,x)]

def reading (g : World) (t x : ℝ) : Probe :=
  (waves g t x,exp (g.twist (t,x)),fun i =>
    AreaWave.a g.v (t,x) * deriv (fun y => waves g t y i) x)

theorem measured (he : sheet W z (t,x) = Reduced.full g (t,x)) :
    waves g t x = W.rates t (x-z) ∧ g.twist (t,x) = W.y t (x-z) .d ∧
    AreaWave.a g.v (t,x) = speed t (W.y t (x-z)) := by
  have hv := (Reduced.join_eq ..).mp he
  have hw : g.v (t,x) = AreaWave.pack (-t-W.y t (x-z) .l) (2*W.y t (x-z) .d-log 2)
      (W.y t (x-z) .w) (LocalWave.gradient t (W.y t (x-z)))
      (amplitude t (W.y t (x-z))) (shear (W.y t (x-z))) := hv.1.symm
  refine ⟨?_,?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := Moor.unpack (v := fun y => g.v (t,y)) hw
    funext i; fin_cases i
    · exact h₁
    · exact h₃
    · exact h₂
    · exact h₄
  · rw [World.twist,AreaWave.b,hw]
    simp [AreaWave.pack]
  change Reduced.speed (Reduced.full g (t,x)) = _
  rw [← he]; exact light ..

namespace Zone
variable (h : Zone g A x z ρ C J W)
include h

theorem sample_eq (hg : Solution P g) (ht : A ≤ t) (hy : |y-x| < C*exp (-A)) :
    reading g t y = sample W t (y-z) := by
  obtain ⟨hw,hd,hv⟩ := measured (h.comparison hg ht hy.le)
  have he : waves g t =ᶠ[𝓝 y] (fun u => W.rates t (u-z)) := by
    filter_upwards [((continuous_id'.sub continuous_const).abs.continuousAt).eventually
      (gt_mem_nhds hy)] with u hu using (measured (h.comparison hg ht (le_of_lt hu))).1
  rw [reading,sample,hw,hd,hv]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  have hh : (fun u => waves g t u j) =ᶠ[𝓝 y] (fun u => W.rates t (u-z) j) :=
    he.mono fun _ hu => congrFun hu _
  exact congrArg (speed t (W.y t (y-z)) * ·)
    (hh.deriv_eq.trans (deriv_comp_sub_const (fun u => W.rates t u j) z y))

theorem near (hg : Solution P g) (hy : |y-x| < C*exp (-A))
    {q N : ℝ → ℝ} {b₀ : ℝ} (hq : Settles W (Realize.interval ρ) q N b₀) :
    Tendsto (Function.uncurry (reading g)) (approaching y) (𝓝 (settled (2*q (y-z)))) := by
  have hi := h.inside (y := y) (by linarith only [hy,abs_nonneg (y-x)])
  have ht : Tendsto (fun p : Point => (p.1,p.2-z)) (approaching y) (approaching (y-z)) :=
    tendsto_fst.prodMk (tendsto_snd.sub_const _)
  apply ((probe_limit (hq.limit _ (abs_le.mp hi))).comp ht).congr'
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop A),
    tendsto_snd.eventually ((continuous_id'.sub continuous_const).abs.continuousAt.eventually
      (gt_mem_nhds hy))] with p hp hp' using (h.sample_eq hg hp hp').symm

end Zone

end
end Tidal.Island
