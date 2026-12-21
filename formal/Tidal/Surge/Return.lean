import Tidal.Surge.Strength

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}

theorem height (a : Train) (i : ℕ) : a.o.e (a.z i) = a.v i^2 := by
  simp [Train.v,Orbit.e,Orbit.j,(a.chain i).left]

theorem bound (h : t ∈ Pulse.leg a i) (hd : 1 ≤ a.d i) :
    a.o.e t ≤ a.v i ^ 2 ∧ a.H i - a.v i ≤ a.o.h t := by
  have hl := drops (a.starts i) h.1
  have hr := drops (a.starts i) (a.chain i).ordered.le
  rw [height] at hl
  rw [height,height] at hr
  have hv := le_of_sq_le_sq hr (a.vpos _).le
  have hh : a.H (i+1) ≤ a.o.h t :=
    a.o.h_le ((a.starts i).trans h.1) h.2
  exact ⟨hl,by linarith only [hv,hh,(a.result i hd).1]⟩

theorem frequent (a : Train) : ∃ᶠ i in atTop, 1/6 < a.r i := by
  intro h
  have hd : Tendsto a.d atTop atTop := a.o.amplitude.comp (Orbit.sequence_atTop a.chain)
  obtain ⟨i,hi⟩ := eventually_atTop.mp ((hd.eventually (eventually_ge_atTop 1)).and h)
  apply recurrent a.o
  filter_upwards [eventually_gt_atTop (a.z i)] with t ht
  obtain ⟨j,hj⟩ := Pulse.cover ((Pulse.zeroes a).monotone (Nat.zero_le i) |>.trans ht.le)
  obtain ⟨k,hk⟩ : ∃ k, t ∈ Pulse.leg a k :=
    (Pulse.legs hj).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have hki : i ≤ k := Nat.le_of_lt_succ ((Pulse.zeroes a).lt_iff_lt.mp (ht.trans_le hk.2))
  obtain ⟨hd,hk'⟩ := hi k hki
  have hr : 2*a.H k*a.r k = a.v k*(1+a.r k^2) := (phase_eq (a.vpos k) (a.vlt k)).2.2
  have hp := (a.vpos k).trans (a.vlt k)
  have hv : 3*a.v k ≤ a.H k := by
    linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hk') hp.le,hr,
      mul_nonneg (a.vpos k).le (sq_nonneg (a.r k))]
  obtain ⟨he,hl⟩ := bound hk hd
  have hs : 2*a.v k ≤ a.o.h t := by linarith only [hv,hl]
  have ha := a.vpos k
  linarith only [he,sq_nonneg (a.v k),pow_le_pow_left₀ (by positivity : 0 ≤ 2*a.v k) hs 2]

theorem upper (a : Train) : IsBoundedUnder (· ≤ ·) atTop a.r :=
  ⟨1,mem_map.mpr (Eventually.of_forall fun i => (a.observed i).2.le)⟩

theorem lower (a : Train) : IsCoboundedUnder (· ≤ ·) atTop a.r :=
  (show IsBoundedUnder (· ≥ ·) atTop a.r from
    ⟨0,mem_map.mpr (Eventually.of_forall fun i => (a.observed i).1.le)⟩).isCoboundedUnder_le

theorem positive_phase (a : Train) : 0 < limsup a.r atTop :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/6)
    (le_limsup_of_frequently_le ((frequent a).mono fun _ h => h.le) (upper a))

end
end Tidal.Surge
