import Tidal.Strip.Across
import Tidal.Bounds.RealAxis

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {ha : Late s a}
  {R : Submodule ℝ (ℂ × P)} {f : α × ℝ → ℂ × P → ℂ} {g : α → ℂ × P → ℂ}

abbrev approaching (x : ℝ) := (atTop : Filter ℝ) ×ˢ 𝓝 x

omit [NormedSpace ℂ P] in
theorem on_ray {r : (α × ℝ) × (ℂ × P) → Prop}
    (hp : Over (s.space (ℂ × P)) (s.space ℝ) (fun z => (z.1,(z.2:ℂ),p z.1)))
    (h : ∀ᶠ z in ((Band.ray ha).space (ℂ × P)).l, r z) :
    ∀ᶠ z in (s.space ℝ).l, ∀ᶠ y in approaching z.2, r ((z.1,y.1),y.2,p z.1) := by
  filter_upwards [Scale.uniform_near (hp.tends.eventually (slices.mp h))] with z hz
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (a z.1)),tendsto_snd.eventually hz]
    with y ht hy
  exact hy y.1 ht

variable (hp : Over (s.space (ℂ × P)) (s.space ℝ) (fun z => (z.1,(z.2:ℂ),p z.1)))
include hp

theorem Fast.limit (hf : Fast (Band.ray ha) R f) :
    ∀ᶠ z in (s.space ℝ).l, Tendsto (fun y : ℝ × ℝ => f (z.1,y.1) (y.2,p z.1))
      (approaching z.2) (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := hf.2
  filter_upwards [on_ray hp h] with z hz
  apply squeeze_zero_norm' hz
  simpa only [Function.comp_def,neg_mul,Real.exp_neg] using!
    ((Real.tendsto_exp_atTop.comp
      ((tendsto_fst (g := 𝓝 z.2)).const_mul_atTop hc)).inv_tendsto_atTop)

theorem base_continuous (hg : Tame s g) :
    ∀ᶠ z in (s.space ℝ).l, ContinuousAt (fun x : ℝ => g z.1 (x,p z.1)) z.2 := by
  filter_upwards [hp.tends.eventually hg.diff] with z hz
  exact hz.continuousAt.comp (f := fun x : ℝ => ((x:ℂ),p z.1))
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt

theorem Fast.asymptote (hf : Fast (Band.ray ha) R (fun z x => f z x - g z.1 x))
    (hg : Tame s g) :
    ∀ᶠ z in (s.space ℝ).l, Tendsto (fun y : ℝ × ℝ => f (z.1,y.1) (y.2,p z.1))
      (approaching z.2) (𝓝 (g z.1 (z.2,p z.1))) := by
  filter_upwards [hf.limit hp,base_continuous hp hg] with z hz hc
  have ht := hz.add (hc.tendsto.comp (tendsto_snd (f := atTop)))
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using ht

omit hp in
theorem uniform_limit {E : Type*} [MetricSpace E] {K : Set ℝ} (hK : IsCompact K)
    {u : ℝ → ℝ → E} {v : ℝ → E} (hv : ∀ x ∈ K, ContinuousAt v x)
    (h : ∀ x ∈ K, Tendsto (Function.uncurry u) (approaching x) (𝓝 (v x))) :
    TendstoUniformlyOn u v atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : ∀ᶠ z : ℝ × ℝ in atTop ×ˢ 𝓝ˢ K, dist (v z.2) (u z.1 z.2) < ε := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    have ht := ((hv x hx).tendsto.comp (tendsto_snd (f := atTop))).dist (h x hx)
    exact ht.eventually (gt_mem_nhds (by simpa))
  exact eventually_prod_principal_iff.mp (he.filter_mono
    (Filter.prod_mono le_rfl principal_le_nhdsSet))

end
end Tidal.Strip
