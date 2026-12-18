import Tidal.AreaWave.System

open Set Filter Topology Real
namespace Tidal.AreaWave
noncomputable section
open scoped Classical ContDiff
open Weaver

/-! Propagation of the momentum constraint, before any estimate
on the size of the solution. -/

theorem second {g : Scalar} {p : Point} (h : ContDiffAt ℝ ∞ g p) (q : Point) :
    ContDiffAt ℝ ∞ (diff q g) p :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem mix {g G : Scalar} {p : Point} {r : ℝ} (h : ContDiffAt ℝ ∞ g p)
    (ht : ∀ᶠ q in 𝓝 p, Along q T g (G q)) (hx : Along p X G r) :
    Along p T (ang g) r := by
  apply (value (second h X)).eq
  rw [mixed h T X]
  apply (value (second h T)).unique
  have he : diff T g =ᶠ[𝓝 p] G := by
    filter_upwards [ht,(h.of_le (m := 1) (by simp)).eventually (by simp)] with q hq hq'
    have hv : Along q T g (diff T g q) :=
      along (hq'.differentiableAt one_ne_zero) (line_diff ..) (line_zero ..)
    exact hv.unique hq
  exact (show HasDerivAt (fun s => G (line p X s)) r 0 from hx).congr_of_eventuallyEq
    (he.comp_tendsto (show Tendsto (line p X) (𝓝 0) (𝓝 p) by
      simpa only [line_zero] using (line_diff p X).continuousAt.tendsto))

theorem linear_zero {f g : ℝ → ℝ} {U : Set ℝ} {t : ℝ}
    (ho : IsOpen U) (hi : U.OrdConnected) (h0 : 0 ∈ U) (ht : t ∈ U)
    (hg : ∀ x ∈ U, ContinuousAt g x)
    (hd : ∀ x ∈ U, HasDerivAt f (g x*f x) x) (hz : f 0 = 0) : f t = 0 := by
  let H (x : ℝ) := exp (-(∫ s in (0:ℝ)..x, g s))
  have hu (x : ℝ) (hx : x ∈ U) :
      HasDerivAt (fun y => f y*H y) 0 x := by
    have hc : ContinuousOn g (uIcc 0 x) := fun y hy =>
      (hg _ (hi.uIcc_subset h0 hx hy)).continuousWithinAt
    have hh := intervalIntegral.integral_hasDerivAt_right
      hc.intervalIntegrable (ContinuousAt.stronglyMeasurableAtFilter ho hg x hx) (hg x hx)
    exact ((hd x hx).mul hh.neg.exp).congr_deriv (by ring)
  have hh := (convex_iff_ordConnected.mpr hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) (fun x hx => (hu x hx).hasDerivWithinAt)
    (C := 0) (by simp) h0 ht
  simp only [hz,zero_mul,sub_zero] at hh
  exact (mul_eq_zero.mp (norm_eq_zero.mp (hh.antisymm (norm_nonneg _)))).resolve_right (exp_pos _).ne'

variable {f : Row} {U : Set ℝ} {v : Point → Fin 6 → ℝ} {p : Point} {t x R : ℝ}


namespace Slab
variable (h : Slab f U v) (hp : p.1 ∈ U)
include h hp

theorem TE : Along p T (E v) (2*a v p*ang (J v) p+(2*d v p-1)*E v p+cross v p) := by
  have hw := value (q := X) (h.sm_w hp)
  have hy := value (q := X) (h.sm_y hp)
  have hu := value (q := X) (h.sm_u hp)
  have hz := value (q := X) (h.sm_z hp)
  have he := (value (q := X) (h.sm_J hp)).unique ((hw.mul hy).add (hu.mul hz))
  apply (((((h.Tw hp).sq).add (h.Ty hp).sq).add (h.Tu hp).sq).add (h.Tz hp).sq).eq
  rw [show ang (J v) p = _ from he]
  unfold E cross ang X
  ring

theorem TJ : Along p T (J v) (a v p*ang (E v) p/2+(2*d v p-1)*J v p) := by
  have hw := value (q := X) (h.sm_w hp)
  have hy := value (q := X) (h.sm_y hp)
  have hu := value (q := X) (h.sm_u hp)
  have hz := value (q := X) (h.sm_z hp)
  have he := (value (q := X) (h.sm_E hp)).unique (((hw.sq.add hy.sq).add hu.sq).add hz.sq)
  apply (((h.Tw hp).mul (h.Ty hp)).add ((h.Tu hp).mul (h.Tz hp))).eq
  rw [show ang (E v) p = _ from he]
  unfold J ang X
  ring

theorem Tbx : Along p T (ang (b v)) (d v p*ang (b v) p - ang (E v) p/2) := by
  apply mix (G := fun q => 2+d v q-E v q/2) (h.sm_b hp)
  · exact (continuous_fst.continuousAt.eventually (h.region.mem_nhds hp)).mono fun q hq => h.Tb hq
  have hb := value (q := X) (h.sm_b hp)
  exact (((Along.const p X 2).add hb.exp).sub
    ((value (q := X) (h.sm_E hp)).divConst 2)).eq (by rw [zero_add]; rfl)

theorem Tlx : Along p T (ang (l v)) (d v p*ang (b v) p) := by
  apply mix (G := fun q => d v q-1) (h.sm_l hp)
  · exact (continuous_fst.continuousAt.eventually (h.region.mem_nhds hp)).mono fun q hq => h.Tl hq
  exact (((value (q := X) (h.sm_b hp)).exp).sub (Along.const p X 1)).eq (by rw [sub_zero]; rfl)

theorem residual : Along p T (constraint v) ((2*d v p-1)*constraint v p) := by
  apply (((h.Ta hp).mul (h.Tbx hp)).add (h.TJ hp)).eq
  unfold constraint
  ring

theorem sm_constraint : ContDiffAt ℝ ∞ (constraint v) p :=
  ((h.sm_a hp).mul (second (h.sm_b hp) X)).add (h.sm_J hp)

omit hp in
theorem propagate (hc : ∀ y, constraint v (0,y) = 0) (ht : t ∈ U) (x : ℝ) :
    constraint v (t,x) = 0 := by
  apply linear_zero (f := fun s => constraint v (s,x)) (g := fun s => 2*d v (s,x)-1)
    h.region h.interval h.start ht _ _ (hc x)
  · intro s hs
    have hh := (h.sm_d (p := (s,x)) hs).continuousAt.comp
      (f := fun t => (t,x)) (by fun_prop)
    exact (continuousAt_const.mul hh).sub continuousAt_const
  exact fun s hs => at_time (h.sm_constraint (p := (s,x)) hs) (h.residual hs)

end Slab

end
end Tidal.AreaWave
