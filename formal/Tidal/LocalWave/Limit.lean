import Tidal.LocalWave.Asymptote

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {ha : Late s a} {S : Submodule ℝ P}
  {u : α × ℝ → ℂ × P → State} {Q : α × ℝ → ℂ × P → ℂ}
variable {r : EndData α (ℂ × P)} {γ : ℝ} {h : Margins s (plane S) r γ}
variable (q : Terminal h (Jets.axis P) u Q)
  (hp : Over (s.space (ℂ × P)) (s.space ℝ) (fun z => (z.1,(z.2:ℂ),p z.1)))
  (hr : ∀ᶠ i in s.l, p i ∈ S) (c : α → ℝ)

include q hp hr

theorem components_limit (j : Fin 4) :
    ∀ᶠ z in (s.space ℝ).l, Tendsto
      (fun y : ℝ × ℝ => (onRay u Q p c z.1).rates y.1 y.2 j)
      (approaching z.2) (𝓝 (rest (r.g z.1 (z.2,p z.1)).re j)) := by
  have ht : Tame s (fun i x => final (r.g i x) j) := by
    by_cases he : j = 0
    · subst j
      exact h.g.tame
    · simp only [final,he,ite_false]
      exact Tame.const s _
  have hs := Fast.asymptote (f := fun z x => component z.2 (u z x) j)
    hp (q.agreement (axis_real S) j) ht
  filter_upwards [hs,Scale.uniform_near (actual q hp hr c)] with z hz he
  have hl := Complex.continuous_re.continuousAt.tendsto.comp hz
  have hh : rest (r.g z.1 (z.2,p z.1)).re j = (final (r.g z.1 (z.2,p z.1)) j).re := by
    by_cases hj : j = 0 <;> simp [rest,final,hj]
  rw [hh]
  apply hl.congr'
  filter_upwards [tendsto_snd.eventually he,tendsto_fst.eventually
    (eventually_ge_atTop (r.start z.1))] with y hy ht'
  have hc := components_cast y.1 ((onRay u Q p c z.1).y y.1 y.2) j
  rw [hy y.1 ht'] at hc
  exact congrArg Complex.re hc.symm

theorem scaled_limit (j : Fin 4) :
    ∀ᶠ z in (s.space ℝ).l, Tendsto
      (fun y : ℝ × ℝ => (onRay u Q p c z.1).scaled y.1 y.2 j) (approaching z.2) (𝓝 0) := by
  filter_upwards [(q.gradients (axis_real S) j).limit hp,
    Scale.uniform_near (actual_gradient q hp hr c j)] with z hz he
  apply (Complex.continuous_re.continuousAt.tendsto.comp hz).congr'
  filter_upwards [tendsto_snd.eventually he,tendsto_fst.eventually
    (eventually_ge_atTop (r.start z.1))] with y hy ht
  exact (hy y.1 ht).symm

theorem physical_limit :
    ∀ᶠ z in (s.space ℝ).l, (onRay u Q p c z.1).Limit z.2 (r.g z.1 (z.2,p z.1)).re
      (Real.exp (r.l z.1 (z.2,p z.1)).re) (c z.1) := by
  have hl := Fast.asymptote (f := fun z x => u z x .l) hp (q.error .l) h.l.tame
  filter_upwards [eventually_all.mpr (components_limit q hp hr c),
    eventually_all.mpr (scaled_limit q hp hr c),q.twist.limit hp,hl,q.decay.limit hp]
    with z hc hs hd hn hq
  refine ⟨hc,hs,?_,?_,?_⟩
  · have H := hd.norm
    simp only [Complex.norm_exp,norm_zero] at H
    exact H
  · exact Real.continuous_exp.continuousAt.tendsto.comp
      (Complex.continuous_re.continuousAt.tendsto.comp hn)
  · have H := (Complex.continuous_re.continuousAt.tendsto.comp hq).add_const (c z.1)
    rw [Complex.zero_re,zero_add] at H
    exact H

end
end Tidal.LocalWave
