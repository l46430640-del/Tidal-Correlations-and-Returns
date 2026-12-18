import Tidal.Return.Radial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
Radial solutions in lambda time. No recurrence or asymptotic assumption is
part of a solution on a ray. T differs from area time by a constant when
the spatial wave number has been absorbed into R.
-/

open Set Filter Topology Real
namespace Tidal.Turn
noncomputable section

theorem deriv_compare {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ u v, HasDerivAt f u t ∧ HasDerivAt g v t ∧ u ≤ v) :
    f b - f a ≤ g b - g a := by
  have hm : MonotoneOn (fun x => g x - f x) (Icc a b) := by
    apply increasing
    intro t ht
    obtain ⟨u, v, hu, hv, huv⟩ := h t ht
    exact ⟨_, hv.sub hu, sub_nonneg.mpr huv⟩
  linarith only [show g a - f a ≤ g b - f b from hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

theorem decreases {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ u, HasDerivAt f u t ∧ u ≤ 0) : f b ≤ f a := by
  have he := deriv_compare (f := f) (g := fun _ => 0) hab fun t ht => by
    obtain ⟨u, hu, hu'⟩ := h t ht
    exact ⟨_, _, hu, hasDerivAt_const t 0, hu'⟩
  simpa using he

theorem RadialAt.dH {R s p n φ : ℝ → ℝ} {t : ℝ} (q : RadialAt R s p n φ t) :
    HasDerivAt (H R s p n φ) (-(R t * sinh (s t))^2/2) t := by
  have hn := q.lapse
  have he : HasDerivAt (fun x => p x^2 + (R x*sinh (s x))^2)
      (-2*n t*(R t*sinh (s t))^2) t := by
    convert (q.hp.pow 2).add ((q.hR.mul q.hs.sinh).pow 2) using 1
    all_goals first | rfl | (simp only [Pi.mul_apply]; ring)
  convert q.hn.add ((he.add q.hφ).div (q.hn.const_mul 4) (by positivity)) using 1
  all_goals first | rfl | (simp only [Pi.add_apply, H]; field_simp; ring)

structure Orbit where
  a : ℝ
  R : ℝ → ℝ
  s : ℝ → ℝ
  p : ℝ → ℝ
  n : ℝ → ℝ
  φ : ℝ → ℝ
  flow : ∀ t, a ≤ t → RadialAt R s p n φ t
  active : 0 < p a ^ 2 + (R a * sinh (s a)) ^ 2

namespace Orbit
variable (o : Orbit) {t u : ℝ}

def T (t : ℝ) := -log (o.R t)
def h := H o.R o.s o.p o.n o.φ
def j (t : ℝ) := o.R t * sinh (o.s t)
def e (t : ℝ) := o.p t ^ 2 + o.j t ^ 2
def amp (t : ℝ) := o.e t / o.R t ^ 2

theorem rpos (ht : o.a ≤ t) : 0 < o.R t := (o.flow t ht).area
theorem npos (ht : o.a ≤ t) : 0 < o.n t := (o.flow t ht).lapse
theorem φpos (ht : o.a ≤ t) : 0 < o.φ t := (o.flow t ht).twist

theorem dT (ht : o.a ≤ t) : HasDerivAt o.T (o.n t) t := by
  have hr := o.rpos ht
  convert ((o.flow t ht).hR.log hr.ne').neg using 1
  all_goals first | rfl | field_simp

theorem de (ht : o.a ≤ t) : HasDerivAt o.e (-2*o.n t*o.j t^2) t := by
  have q := o.flow t ht
  convert (q.hp.pow 2).add ((q.hR.mul q.hs.sinh).pow 2) using 1
  all_goals first | rfl | (simp only [j, Pi.mul_apply]; ring)

theorem dh (ht : o.a ≤ t) : HasDerivAt o.h (-o.j t^2/2) t := (o.flow t ht).dH

theorem damp (ht : o.a ≤ t) :
    HasDerivAt o.amp (2*o.n t*(o.p t)^2/o.R t^2) t := by
  have hr := o.rpos ht
  convert (o.de ht).div ((o.flow t ht).hR.pow 2) (by simp only [Pi.pow_apply]; positivity) using 1
  all_goals first | rfl | (simp only [e, Pi.pow_apply]; field_simp; ring)

theorem constraint (ht : o.a ≤ t) :
    4*o.n t*(o.h t-o.n t) = o.e t+o.φ t := by
  have := o.npos ht
  unfold h H e j
  rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity)]

theorem n_lt (ht : o.a ≤ t) : o.n t < o.h t := by
  have := o.npos ht
  have := o.φpos ht
  unfold h H
  exact lt_add_of_pos_right _ (by positivity)

theorem hpos (ht : o.a ≤ t) : 0 < o.h t := (o.npos ht).trans (o.n_lt ht)

theorem e_lt (ht : o.a ≤ t) : o.e t < o.h t^2 := by
  linarith only [o.constraint ht, o.φpos ht, sq_nonneg (o.h t-2*o.n t)]

theorem p_lt (ht : o.a ≤ t) : |o.p t| < o.h t := by
  apply lt_of_pow_lt_pow_left₀ 2 (o.hpos ht).le
  rw [sq_abs]
  have he := o.e_lt ht
  unfold e at he
  linarith [sq_nonneg (o.j t)]

theorem j_lt (ht : o.a ≤ t) : |o.j t| < o.h t := by
  apply lt_of_pow_lt_pow_left₀ 2 (o.hpos ht).le
  rw [sq_abs]
  have he := o.e_lt ht
  unfold e at he
  linarith [sq_nonneg (o.p t)]

theorem T_strict : StrictMonoOn o.T (Ici o.a) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun t ht => (o.dT ht).continuousAt.continuousWithinAt
  intro t ht
  have ht' : o.a ≤ t := interior_subset ht
  rw [(o.dT ht').deriv]
  exact o.npos ht'

theorem h_le (ht : o.a ≤ t) (hu : t ≤ u) : o.h u ≤ o.h t :=
  decreases hu fun x hx => ⟨_, o.dh (ht.trans hx.1), by linarith [sq_nonneg (o.j x)]⟩

theorem n_le (ht : o.a ≤ t) (hu : t ≤ u) : o.n u ≤ o.n t :=
  decreases hu fun _ hx =>
    ⟨_, (o.flow _ (ht.trans hx.1)).hn, by linarith [o.φpos (ht.trans hx.1)]⟩

theorem R_le (ht : o.a ≤ t) (hu : t ≤ u) : o.R u ≤ o.R t :=
  decreases hu fun _ hx =>
    ⟨_, (o.flow _ (ht.trans hx.1)).hR, mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (o.npos (ht.trans hx.1)).le) (o.rpos (ht.trans hx.1)).le⟩

theorem amp_le (ht : o.a ≤ t) (hu : t ≤ u) : o.amp t ≤ o.amp u := by
  have hm : MonotoneOn o.amp (Icc t u) := by
    apply increasing
    intro x hx
    have := o.npos (ht.trans hx.1)
    exact ⟨_, o.damp (ht.trans hx.1), by positivity⟩
  exact hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu

theorem amp_pos (ht : o.a ≤ t) : 0 < o.amp t :=
  lt_of_lt_of_le (div_pos o.active (sq_pos_of_pos (o.rpos le_rfl))) (o.amp_le le_rfl ht)

theorem amp_eq (ht : o.a ≤ t) :
    o.amp t = (o.p t/o.R t)^2 + sinh (o.s t)^2 := by
  have := o.rpos ht
  unfold amp e j
  field_simp

theorem simple (ht : o.a ≤ t) (hz : o.s t = 0) : o.p t ≠ 0 := by
  have he := o.amp_pos ht
  intro hp
  simp [o.amp_eq ht, hz, hp] at he

theorem area_eq (ht : o.a ≤ t) : exp (-o.T t) = o.R t := by
  simp [T, exp_log (o.rpos ht)]

theorem T_le (ht : o.a ≤ t) (hu : t ≤ u) : o.T t ≤ o.T u :=
  o.T_strict.monotoneOn ht (ht.trans hu) hu

theorem T_atTop : Tendsto o.T atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  let c := o.amp o.a * exp (-B)^2 / (4 * o.h o.a)
  have hc : 0 < c := by
    have := o.hpos le_rfl
    have := o.amp_pos le_rfl
    unfold c
    positivity
  filter_upwards [eventually_ge_atTop o.a,
    eventually_ge_atTop (o.a + (B - o.T o.a)/c)] with u hu hu'
  by_contra! h
  have hl := deriv_compare (f := fun t => c*t) (g := o.T) hu fun t ht => by
    refine ⟨_, _, (hasDerivAt_id' t).const_mul c, o.dT ht.1, ?_⟩
    rw [mul_one, div_le_iff₀ (by have := o.hpos le_rfl; positivity)]
    have hr : exp (-B) ≤ o.R t := by
      rw [← o.area_eq ht.1, exp_le_exp]
      exact neg_le_neg ((o.T_le ht.1 ht.2).trans h.le)
    have he : o.amp o.a * exp (-B)^2 ≤ o.e t := by
      apply le_trans (mul_le_mul (o.amp_le le_rfl ht.1)
        (pow_le_pow_left₀ (exp_pos _).le hr 2) (sq_nonneg _) (o.amp_pos ht.1).le)
      unfold amp
      rw [div_mul_cancel₀ _ (sq_pos_of_pos (o.rpos ht.1)).ne']
    linarith only [he, o.constraint ht.1, o.φpos ht.1, sq_nonneg (o.n t),
      mul_le_mul_of_nonneg_left (o.h_le le_rfl ht.1) (o.npos ht.1).le]
  linarith only [hl, h, (div_le_iff₀ hc).mp (le_sub_iff_add_le'.mpr hu')]

theorem time_after (ht : o.a ≤ t) {x : ℝ} (hx : o.T t ≤ x) :
    ∃ u, t ≤ u ∧ o.T u = x := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop t).and (o.T_atTop.eventually
    (eventually_ge_atTop x))).exists
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (f := o.T) hb
    (fun _ hw => (o.dT (ht.trans hw.1)).continuousAt.continuousWithinAt)
      (show x ∈ Icc (o.T t) (o.T b) from ⟨hx,hb'⟩)
  exact ⟨u,hu.1,he⟩

end Orbit
end
end Tidal.Turn
