import Tidal.Liouville.Launch
import Tidal.Liouville.Lightspeed

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

open Tidal.Data
variable {o w : Orbit} {C s : ℝ}

/-! Put both momenta and both transverse variables under the
same volume measure. The start may precede the first good section. -/

def limitMap (o : Orbit) (c : ℝ) (z : Launch) :=
  endpoint o (label c z.1) z.2

private theorem by_bounds {f : Launch → ℝ} {g d : ℝ → Launch → ℝ}
    (hg : ∀ t ≥ 0, Continuous (g t)) (hd : ∀ t ≥ 0, Continuous (d t))
    (he : ∀ t ≥ 0, ∀ z, |g t z-f z| ≤ d t z)
    (hl : ∀ z, Tendsto (fun t => d t z) atTop (𝓝 0)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨t,ht,hx⟩ := ((eventually_ge_atTop (0:ℝ)).and ((hl x).eventually_lt_const hp)).exists
  filter_upwards [((hd t ht).tendsto x).eventually_lt_const hx,
    Metric.tendsto_nhds.mp ((hg t ht).tendsto x) _ hp] with y hy hy'
  rw [Real.dist_eq] at hy' ⊢
  rw [abs_sub_lt_iff] at hy' ⊢
  have hy'' := abs_le.mp (he t ht y)
  have hx' := abs_le.mp (he t ht x)
  constructor <;> linarith

theorem continuous_limit (h : Tail w C) (hs : 0 ≤ s) (c : ℝ)
    (ha : ∀ m p, Arrives w m (fun t => path o m p (t+s)) (endpoint o m p)) :
    Continuous (limitMap o c) := by
  refine continuous_pi fun i => ?_
  have hg (t : ℝ) (ht : 0 ≤ t) :=
    (continuous_apply i).comp (continuous_path o c (add_nonneg ht hs))
  fin_cases i
  · exact by_bounds (d := fun t _ => budget w t) hg (fun _ _ => continuous_const)
      (fun _ ht z => (ha _ _).angle _ ht) (fun _ => vanishes_budget w)
  apply by_bounds (d := fun t z => drift w (label c z.1) t) hg
  · intro t _
    unfold drift M label
    fun_prop
  · exact fun _ ht _ => (ha _ _).rho _ ht
  exact fun _ => drift_zero h _

def regularPoint (o : Orbit) (c : ℝ) (z : Launch) :=
  (limitMap o c z 1 ≠ 0 ∧ sin (limitMap o c z 0) ≠ 0)

theorem population (c : ℝ) (hc : Continuous (limitMap o c))
    (hp : ∀ m, ∀ᵐ p ∂volume, endpoint o m p 1 ≠ 0 ∧ sin (endpoint o m p 0) ≠ 0) :
    ∀ᵐ z : Launch ∂volume, regularPoint o c z := by
  have hm : MeasurableSet {z | regularPoint o c z} := by
    exact ((isOpen_ne_fun ((continuous_apply 1).comp hc) continuous_const).inter
      (isOpen_ne_fun (continuous_sin.comp ((continuous_apply 0).comp hc)) continuous_const)).measurableSet
  exact (Measure.ae_prod_iff_ae_ae hm).mpr (.of_forall fun m => hp (label c m))

theorem regular_ae (h : Tail o C) (h0 : o.a = 0) (c : ℝ) :
    ∀ᵐ z : Launch ∂volume, regularPoint o c z := by
  have hc := continuous_limit (o := o) h le_rfl c (fun m p => by
    simpa using arrival h h0 m p)
  exact population c hc (generic h h0)

theorem fast_ae (h : Tail o C) (h0 : o.a = 0) (c : ℝ) :
    ∀ᵐ z : Launch ∂volume, Fast (velocity o (label c z.1) (path o (label c z.1) z.2)) :=
  (regular_ae h h0 c).mono fun _ hz => (arrival h h0 _ _).fast h hz.1

end
end Tidal.Liouville
