import Tidal.Kinetic.Estimate

open Set Filter Topology Real
namespace Tidal.Turn.Orbit
noncomputable section
variable (o : Orbit) {t u : ℝ}

/-- A rational version of the optimal gain, sufficient for recurrence. -/
theorem amplification (ht : o.a ≤ t) (hz : o.s t = 0) (hu : t ≤ u) :
    8*o.amp t ≤ (5+3*(o.R u/o.R t)^2)*o.amp u := by
  obtain ⟨q,h,hq⟩ := Kinetic.critical
  have hr : o.R u/o.R t ≤ 1 := (div_le_one (o.rpos ht)).mpr (o.R_le ht hu)
  have hl := div_pos (o.rpos (ht.trans hu)) (o.rpos ht)
  have hh : 0 ≤ 1-(o.R u/o.R t)^2 := sub_nonneg.mpr (by nlinarith only [hr,hl])
  linarith only [h.growth ht hz hu,mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hq.le) hh) (o.amp_pos (ht.trans hu)).le]

theorem amplitude : Tendsto o.amp atTop atTop := by
  have hD := o.amp_pos le_rfl
  let S := o.amp '' Ici o.a
  have hs : S.Nonempty := ⟨o.amp o.a, o.a, self_mem_Ici, rfl⟩
  have ub : ¬ BddAbove S := by
    intro h
    let D := sSup S
    have hd : ∀ x, o.a ≤ x → o.amp x ≤ D := fun x hx => le_csSup h ⟨x,hx,rfl⟩
    have hp := hD.trans_le (hd _ le_rfl)
    obtain ⟨_,⟨b,hb,rfl⟩,hb'⟩ := exists_lt_of_lt_csSup hs (show 7*D/8 < D by linarith)
    obtain ⟨t,ht,hz⟩ := o.zero_later hb
    have ha := le_trans hb ht.le
    obtain ⟨u,hu,hT⟩ := o.time_after ha (le_add_of_nonneg_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    have hr : o.R u/o.R t = 1/2 := by
      rw [← o.area_eq (ha.trans hu),← o.area_eq ha,hT,neg_add,exp_add,exp_neg (log 2),
        exp_log two_pos,mul_div_cancel_left₀ _ (exp_pos _).ne',one_div]
    have hg := o.amplification ha hz hu
    rw [hr] at hg
    linarith only [hb',hg,hd u (ha.trans hu),o.amp_le hb ht.le,hp]
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨x,hx,hx'⟩ : ∃ x, o.a ≤ x ∧ b < o.amp x := by
    by_contra! hn
    apply ub
    refine ⟨b, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  filter_upwards [eventually_ge_atTop x] with y hy using hx'.le.trans (o.amp_le hx hy)

/-- Late dynamics on the actual zero section, with no assumption that
there is even one return, or that the two principal speeds have a gap. -/
theorem returns (A : ℝ) :
    ∃ z : ℕ → ℝ, A ≤ o.T (z 0) ∧ Tendsto (o.T ∘ z) atTop atTop ∧
      Tendsto (o.amp ∘ z) atTop atTop ∧
      ∀ i, o.Crossing (z i) (z (i+1)) ∧
        Result (o.h (z i)) (o.h (z (i+1))) |o.p (z i)| |o.p (z (i+1))| (o.amp (z i)) := by
  obtain ⟨b,hb,hT,hd⟩ := ((eventually_ge_atTop o.a).and
    ((o.T_atTop.eventually (eventually_ge_atTop A)).and
    (o.amplitude.eventually (eventually_ge_atTop 1)))).exists
  obtain ⟨t,ht,hz⟩ := o.zero_later hb
  obtain ⟨z,hz',h⟩ := sequence (hb.trans ht.le) hz
  have hm : StrictMono z := strictMono_nat_of_lt_succ fun i => (h i).ordered
  refine ⟨z, by rw [hz']; exact hT.trans (o.T_le hb ht.le),
    o.T_atTop.comp (sequence_atTop h), o.amplitude.comp (sequence_atTop h), fun i => ⟨h i, ?_⟩⟩
  apply (h i).bound
  have h0 := hm.monotone (Nat.zero_le i)
  rw [hz'] at h0
  exact hd.trans (o.amp_le hb (ht.le.trans h0))

end
end Tidal.Turn.Orbit
