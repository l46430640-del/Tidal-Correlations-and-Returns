import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Disk
noncomputable section
open scoped NNReal

/-- An integrable envelope on the time axis. Extension by zero allows an arbitrary
terminal time and does not introduce continuity assumptions at either endpoint. -/
structure Clock where
  rate : ℝ → ℝ
  nonneg : ∀ s, 0 ≤ rate s
  finite : Integrable rate

namespace Clock

def tail (c : Clock) (t : ℝ) := ∫ s in Ioi t, c.rate s

variable (c : Clock)

theorem tail_nonneg (t : ℝ) : 0 ≤ c.tail t := integral_nonneg c.nonneg

theorem antitone_tail : Antitone c.tail :=
  fun _ _ h => setIntegral_mono_set c.finite.integrableOn (.of_forall c.nonneg)
    (.of_forall (Ioi_subset_Ioi h))

theorem tail_zero : Tendsto c.tail atTop (𝓝 0) := tendsto_integral_Ioi_zero tendsto_id

theorem difference (a b : ℝ) : c.tail a - c.tail b = ∫ s in a..b, c.rate s := by
  rcases le_total a b with h|h
  · exact intervalIntegral.integral_Ioi_sub_Ioi c.finite.integrableOn h
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_Ioi_sub_Ioi
      c.finite.integrableOn h, neg_sub, tail, tail]

theorem continuous_tail : Continuous c.tail := by
  refine (continuous_const (y := c.tail 0) |>.sub (c.finite.continuous_primitive 0)).congr ?_
  intro b
  simp only [Pi.sub_apply, ← c.difference, sub_sub_cancel]

/-- Remaining radial margin for a point initially at distance `r` from the boundary. -/
def gap (r t : ℝ) := r - c.tail t

theorem continuous_gap (r : ℝ) : Continuous (c.gap r) :=
  continuous_const.sub c.continuous_tail

theorem mono_gap (r : ℝ) : Monotone (c.gap r) :=
  fun _ _ h => sub_le_sub_left (c.antitone_tail h) r

theorem gap_le (r t : ℝ) : c.gap r t ≤ r := sub_le_self _ (c.tail_nonneg t)

theorem gap_eq (r a : ℝ) :
    c.gap r = fun b => c.gap r a + ∫ s in a..b, c.rate s := by
  ext b
  rw [← c.difference, gap, gap]
  ring

theorem ac_gap (r a b : ℝ) : AbsolutelyContinuousOnInterval (c.gap r) a b := by
  rw [c.gap_eq r a]
  exact (contDiffOn_const (c := c.gap r a) (𝕜 := ℝ) (n := 1)).absolutelyContinuousOnInterval
    |>.add (c.finite.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
      left_mem_uIcc)

theorem deriv_gap (r : ℝ) : ∀ᵐ t, HasDerivAt (c.gap r) (c.rate t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral c.finite.locallyIntegrable] with t ht
  rw [c.gap_eq r 0]
  exact (ht 0).const_add _

end Clock

/-- Composition on just the compact range in question suffices. -/
theorem ac_comp {a b : ℝ} {f g : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : LipschitzOnWith K g s)
    (hm : MapsTo f (uIcc a b) s) : AbsolutelyContinuousOnInterval (fun x => g (f x)) a b := by
  unfold AbsolutelyContinuousOnInterval at *
  apply squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) _
    (by simpa only [mul_zero] using hf.const_mul (K : ℝ))
  filter_upwards [Filter.mem_inf_of_right
    (Filter.mem_principal_self (AbsolutelyContinuousOnInterval.disjWithin a b))] with E hE
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    hg.dist_le_mul _ (hm (hE.1 i hi).1) _ (hm (hE.1 i hi).2)

namespace Clock
variable {c : Clock} {a r : ℝ}

/-- Time change by the accumulated rate, valid across idle intervals and with no
pointwise regularity requirement on the rate. -/
theorem substitute (ha : 0 < c.gap r a) {p q : ℝ → ℝ}
    (hp : ContDiffOn ℝ 1 p (Ioi 0)) (hq : ContinuousOn q (Ioi 0))
    (hd : ∀ x, 0 < x → HasDerivAt p (q x) x) :
    IntegrableOn (fun t => c.rate t * q (c.gap r t)) (Ioi a) ∧
    (∫ t in Ioi a, c.rate t * q (c.gap r t)) = p r - p (c.gap r a) := by
  let D := Icc (c.gap r a) r
  have hm : MapsTo (c.gap r) (Ici a) D :=
    fun t ht => ⟨c.mono_gap r ht, c.gap_le _ _⟩
  have hs : D ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq.mono hs)
  have hi : IntegrableOn (fun t => c.rate t * q (c.gap r t)) (Ioi a) := by
    refine c.finite.integrableOn.mul_bdd (c := M)
      ((hq.comp (c.continuous_gap r).continuousOn
      (fun _ ht => hs (hm (Ioi_subset_Ici_self ht)))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hM _ (hm (Ioi_subset_Ici_self ht))
  refine ⟨hi, tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi a hi
    (tendsto_id (α := ℝ))) ?_⟩
  have hg : Tendsto (c.gap r) atTop (𝓝 r) := by
    simpa only [sub_zero] using! c.tail_zero.const_sub r
  have ht := ((hp.continuousOn.continuousAt
    (isOpen_Ioi.mem_nhds (show r ∈ Ioi 0 from ha.trans_le (c.gap_le _ _)))).tendsto.comp hg).sub_const (p (c.gap r a))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨K,hK⟩ := (hp.mono hs).exists_lipschitzOnWith (by decide)
    (convex_Icc _ _) isCompact_Icc
  have hsub : uIcc a b ⊆ Ici a := by rw [uIcc_of_le hb]; exact Icc_subset_Ici_self
  change p (c.gap r b) - _ = ∫ t in a..b, _
  rw [← (ac_comp (c.ac_gap r a b) hK (hm.mono_left hsub)).integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [c.deriv_gap r] with t ht' h
  have hx : 0 < c.gap r t := hs (hm (hsub (uIoc_subset_uIcc h)))
  rw [mul_comm]
  exact ((hd _ hx).comp t ht').deriv

end Clock

end
end Tidal.Disk
