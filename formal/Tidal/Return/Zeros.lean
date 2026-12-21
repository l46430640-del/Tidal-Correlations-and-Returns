import Tidal.Return.Virial

open Set Filter Topology Real
namespace Tidal.Turn.Orbit
noncomputable section
variable (o : Orbit) {t u : ℝ}

theorem drift (ht : o.a ≤ t) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    HasDerivAt (fun u => 2*o.h u-σ*o.p u) (o.R t^2*(1-exp (-2*σ*o.s t))/2) t := by
  apply (((o.dh ht).const_mul 2).sub ((o.flow t ht).hp.const_mul σ)).congr_deriv
  rcases hs with rfl|rfl
  · rw [show -2*1*o.s t = -o.s t + -o.s t by ring,exp_add,j,sinh_eq,cosh_eq,exp_neg]
    field_simp
    ring
  rw [show -2*(-1)*o.s t = o.s t + o.s t by ring,exp_add,j,sinh_eq,cosh_eq,exp_neg]
  field_simp
  ring

/-- Neither sign can persist in a nontrivial solution. -/
theorem pos_later (ht : o.a ≤ t) : ∃ u, t ≤ u ∧ 0 < o.s u := by
  by_contra! h
  have hp := (abs_lt.mp (o.p_lt ht)).1
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop t).and
    (o.h_zero.eventually (gt_mem_nhds (show 0 < o.h t/3 by have := o.hpos ht; positivity)))).exists
  have hm : MonotoneOn (fun x => 2*o.h x + o.p x) (Icc t b) := by
    apply increasing
    intro x hx
    have hu := ht.trans hx.1
    have hd := o.drift hu (Or.inr rfl : (-1:ℝ) = 1 ∨ (-1:ℝ) = -1)
    simp only [neg_one_mul,sub_neg_eq_add] at hd
    refine ⟨_,hd,div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)) zero_le_two⟩
    rw [exp_le_one_iff]
    linarith only [h x hx.1]
  have hl : 2*o.h t + o.p t ≤ 2*o.h b + o.p b :=
    hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  linarith only [hb', hp, hl, (abs_lt.mp (o.p_lt (ht.trans hb))).2]

def flip : Orbit where
  a := o.a
  R := o.R
  s := -o.s
  p := -o.p
  n := o.n
  φ := o.φ
  flow := fun t h => reflect (o.flow t h)
  active := by simpa [sinh_neg] using o.active

theorem neg_later (ht : o.a ≤ t) : ∃ u, t ≤ u ∧ o.s u < 0 := by
  simpa [flip] using o.flip.pos_later ht

theorem s_cont (ht : o.a ≤ t) (b : ℝ) : ContinuousOn o.s (Icc t b) :=
  fun _ hx => (o.flow _ (ht.trans hx.1)).hs.continuousAt.continuousWithinAt

theorem zero_later (ht : o.a ≤ t) : ∃ u, t < u ∧ o.s u = 0 := by
  obtain ⟨x,hx,hx'⟩ := o.neg_later ht
  obtain ⟨y,hy,hy'⟩ := o.pos_later (ht.trans hx)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hy (o.s_cont (ht.trans hx) y)
    (show (0:ℝ) ∈ Icc (o.s x) (o.s y) from ⟨hx'.le,hy'.le⟩)
  exact ⟨u, hx.trans_lt (hu.1.lt_of_ne (by rintro rfl; exact hx'.ne he)), he⟩

structure Crossing (o : Orbit) (t u : ℝ) : Prop where
  start : o.a ≤ t
  ordered : t < u
  left : o.s t = 0
  right : o.s u = 0
  inside : ∀ x ∈ Ioo t u, 0 < o.p t * o.s x

theorem next_exists (ht : o.a ≤ t) (hz : o.s t = 0) : ∃ u, o.Crossing t u := by
  let f : ℝ → ℝ := fun x => o.p t * o.s x
  have h0 : f t = 0 := by simp [f, hz]
  have hp := o.simple ht hz
  have hd : HasDerivAt f (o.p t*o.p t) t := (o.flow _ ht).hs.const_mul _
  have hh : ∀ᶠ x in 𝓝[>] t, 0 < f x := by
    filter_upwards [(hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually
      (lt_mem_nhds (mul_self_pos.mpr hp)), self_mem_nhdsWithin] with x hx ht'
    rw [slope_def_field,h0,sub_zero] at hx
    exact (div_pos_iff_of_pos_right (sub_pos.mpr (show t < x from ht'))).mp hx
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨c,hc,hc'⟩ := exists_between (show t < b from hb)
  obtain ⟨d,hd,hd'⟩ := o.zero_later (ht.trans hc.le)
  have hfc : ContinuousOn f (Icc c d) := continuousOn_const.mul (o.s_cont (ht.trans hc.le) d)
  have hclosed := hfc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
  have hcpt := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨u,hu,hl⟩ := hcpt.exists_isLeast ⟨d,right_mem_Icc.mpr hd.le, by simp [f,hd']⟩
  have he : f u = 0 := hu.2
  refine ⟨u,ht,hc.trans_le hu.1.1,hz,(mul_eq_zero.mp he).resolve_left hp,?_⟩
  intro x hx
  rcases le_total x c with hxc | hxc
  · exact hb' ⟨hx.1, hxc.trans_lt hc'⟩
  have hdx := hx.2.le.trans hu.1.2
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hxc (hfc.mono (Icc_subset_Icc_right hdx))
    (show (0:ℝ) ∈ Icc (f x) (f c) from ⟨h, le_of_lt (hb' ⟨hc,hc'⟩)⟩)
  exact hx.2.not_ge ((hl (show y ∈ Icc c d ∩ f ⁻¹' {0} from
    ⟨⟨hy.1,hy.2.trans hdx⟩,hy'⟩)).trans hy.2)

variable {o}

theorem Crossing.sign (h : o.Crossing t u) (x : ℝ) (hx : x ∈ Icc t u) : 0 ≤ o.p t * o.s x := by
  rcases hx.1.eq_or_lt with rfl | hl
  · simp [h.left]
  rcases hx.2.eq_or_lt with rfl | hr
  · simp [h.right]
  exact (h.inside x ⟨hl,hr⟩).le

theorem Crossing.unique (h : o.Crossing t u) {w : ℝ} (h' : o.Crossing t w) : u = w := by
  rcases lt_trichotomy u w with hlt | he | hgt
  · simpa [h.right] using h'.inside u ⟨h.ordered,hlt⟩
  · exact he
  · simpa [h'.right] using h.inside w ⟨h'.ordered,hgt⟩

theorem Crossing.falling (h : o.Crossing t u) :
    StrictAntiOn (fun x => o.p t*o.p x) (Icc t u) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..)
  · exact fun x hx => ((o.flow _ (h.start.trans hx.1)).hp.const_mul _).continuousAt.continuousWithinAt
  intro x hx
  rw [interior_Icc] at hx
  have ht := h.start.trans hx.1.le
  rw [((o.flow _ ht).hp.const_mul (o.p t)).deriv]
  have hf : 0 < o.p t * sinh (o.s x) := by
    rw [mul_pos_iff, sinh_pos_iff, sinh_neg_iff]
    exact mul_pos_iff.mp (h.inside _ hx)
  linarith only [mul_pos (mul_pos hf (sq_pos_of_pos (o.rpos ht))) (cosh_pos (o.s x))]

theorem Crossing.turn (h : o.Crossing t u) : ∃! x, x ∈ Ioo t u ∧ o.p x = 0 := by
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_zero (f' := o.p) h.ordered (o.s_cont h.start u)
    (h.left.trans h.right.symm) (fun _ hy => (o.flow _ (h.start.trans hy.1.le)).hs)
  refine ⟨x, ⟨hx,he⟩, ?_⟩
  rintro y ⟨hy,hy'⟩
  exact h.falling.injOn (Ioo_subset_Icc_self hy) (Ioo_subset_Icc_self hx)
    (by simp only [hy',he])

theorem Crossing.reversal (h : o.Crossing t u) : o.p t * o.p u < 0 := by
  obtain ⟨x,⟨hx,he⟩,_⟩ := h.turn
  simpa [he] using h.falling (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr h.ordered.le) hx.2

theorem Crossing.bound (h : o.Crossing t u) (hd : 1 ≤ o.amp t) :
    Result (o.h t) (o.h u) |o.p t| |o.p u| (o.amp t) := by
  have he : o.amp t = (|o.p t|/o.R t)^2 := by
    simp [o.amp_eq h.start,h.left,div_pow]
  rw [he] at hd ⊢
  exact one_turn h.ordered.le (fun _ hx => o.flow _ (h.start.trans hx.1)) h.sign
    h.left h.right h.reversal hd

/-- A complete enumeration, starting at any prescribed crossing. -/
theorem sequence (ht : o.a ≤ t) (hz : o.s t = 0) :
    ∃ z : ℕ → ℝ, z 0 = t ∧ ∀ i, o.Crossing (z i) (z (i+1)) := by
  let Z := {x // o.a ≤ x ∧ o.s x = 0}
  have hnext : ∀ x : Z, ∃ y : Z, o.Crossing x y := by
    intro x
    obtain ⟨y,h⟩ := o.next_exists x.property.1 x.property.2
    exact ⟨⟨y,h.start.trans h.ordered.le,h.right⟩,h⟩
  choose g hg using hnext
  let z : ℕ → Z := Nat.rec ⟨t,ht,hz⟩ (fun _ x => g x)
  exact ⟨fun i => (z i).val, rfl, fun i => hg (z i)⟩

theorem sequence_atTop {z : ℕ → ℝ} (h : ∀ i, o.Crossing (z i) (z (i+1))) :
    Tendsto z atTop atTop := by
  have hm : StrictMono z := strictMono_nat_of_lt_succ fun i => (h i).ordered
  have hu : ¬ BddAbove (range z) := by
    intro hb
    let x := ⨆ i, z i
    have hx : ∀ i, z i < x := fun i => (h i).ordered.trans_le (le_ciSup hb _)
    have hx' := (h 0).start.trans (hx 0).le
    have ht : Tendsto z atTop (𝓝 x) := tendsto_atTop_ciSup hm.monotone hb
    have hz : o.s x = 0 := by
      have hc := (o.flow _ hx').hs.continuousAt.tendsto.comp ht
      exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' (Eventually.of_forall
        fun i => (h i).left.symm))
    have ht' : Tendsto z atTop (𝓝[≠] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun i => (hx i).ne⟩
    obtain ⟨i,hi⟩ := (ht'.eventually ((o.flow _ hx').hs.eventually_ne (c := 0)
      (o.simple hx' hz))).exists
    exact hi (h i).left
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨i,hi⟩ : ∃ i, b < z i := by
    by_contra! hn
    exact hu ⟨b,forall_mem_range.mpr hn⟩
  filter_upwards [eventually_ge_atTop i] with j hj using hi.le.trans (hm.monotone hj)

end
end Tidal.Turn.Orbit
