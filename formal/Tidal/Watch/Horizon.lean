import Tidal.Watch.Certify
import Tidal.Watch.Expansion

open Set Filter Topology Real
namespace Tidal.Watch.Horizon
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

variable {T Z r : ℕ → ℝ} {a b c : ℝ} {ι : Type*} {F : ℝ → ℕ → ι}

theorem Rate.covers (H : Rate Z T) (ha : 0 < a) (hc : h*a < c) :
    ∀ᶠ i in atTop, ∀ y, |y-Z i| ≤ 4*exp (-(c*T i)) → Matches (Z i) y ⌊a*T i⌋₊ := by
  obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀' hpos).mpr hc)
  filter_upwards [separate H ha hb,longer H (ha.trans hb) ((lt_div_iff₀' hpos).mp hb')]
    with i hs he y hy
  apply certify (H.point i) hs.1 hs.2
  rw [abs_sub_comm]
  linarith only [hy,he]

/-- A tested interval can no longer force a symbol once it contains
a whole cylinder. -/
theorem Rate.upper (H : Rate Z T) (hf : Readout F)
    (hr : ∀ᶠ i in atTop, |r i-Z i| ≤ 3/2*exp (-(c*T i)))
    (hb : 0 < b) (hc : c < h*b) :
    ∀ᶠ i in atTop, ∃ j ≤ ⌊b*T i⌋₊, j ∈ disputed F (r i) (exp (-(c*T i))) := by
  have hu := (H.cost _ _ hb (Horizon.trial H.top hb)).sub (H.top.const_div_atTop (2*log 2))
  rw [sub_zero] at hu
  filter_upwards [hr,hu.eventually_const_lt hc,H.top.eventually (eventually_gt_atTop 0)]
    with i hi he hp
  apply hf.diff (H.point i) hi
  rw [← sub_div,lt_div_iff₀ hp] at he
  rw [← log_le_log_iff (len_pos _ _) (by positivity),
    log_div (exp_pos _).ne' two_ne_zero,log_exp]
  linarith only [he,(abs_le.mp ((H.point i).information ⌊b*T i⌋₊)).1]

theorem Rate.fixed (H : Rate Z T) (hf : Readout F)
    (hr : ∀ᶠ i in atTop, |r i-Z i| ≤ 3/2*exp (-(c*T i)))
    (ha : 0 < a) (hc : h*a < c) :
    ∀ᶠ i in atTop, ∀ j < ⌊a*T i⌋₊, j ∉ disputed F (r i) (exp (-(c*T i))) := by
  filter_upwards [hr,H.covers ha hc] with i hi he
  have good (y) (hy : y ∈ input (r i) (exp (-(c*T i)))) :
      ∀ j < ⌊a*T i⌋₊, F y j = F (Z i) j := by
    have h₀ := (he y (by
      linarith only [hy.2,hi,abs_sub_le y (r i) (Z i),abs_sub_comm (r i) y,exp_pos (-(c*T i))])).2
    refine hf.fixed _ _ _ hy.1 (H.point i) (fun j hj => ?_) (fun j hj => (h₀ j (by omega)).1)
    apply PNat.eq
    rw [hy.1.nat_digit,(H.point i).nat_digit]
    exact (h₀ _ hj.le).2
  rintro j hj ⟨x,hx,y,hy,hn⟩
  exact hn ((good x hx _ hj).trans (good y hy _ hj).symm)

theorem Rate.limit (H : Rate Z T) (hf : Readout F)
    (hr : ∀ᶠ i in atTop, |r i-Z i| ≤ 3/2*exp (-(c*T i)))
    (hc : 0 < c) :
    Tendsto (fun i => common F (r i) (exp (-(c*T i)))/T i) atTop (𝓝 (c/h)) := by
  have hp := div_pos hc hpos
  refine tendsto_order.mpr ⟨fun A hA => ?_,fun A hA => ?_⟩
  · obtain ⟨b,hb,h₁⟩ := exists_between (max_lt hA hp)
    obtain ⟨ha,hb⟩ := max_lt_iff.mp hb
    filter_upwards [H.fixed hf hr hb ((lt_div_iff₀' hpos).mp h₁),
      H.top.eventually (eventually_gt_atTop 0),(Horizon.trial H.top hb).eventually_const_lt ha,
      H.upper hf hr (hp.trans (lt_add_one _)) ((div_lt_iff₀' hpos).mp (lt_add_one _))]
      with i he hi hk hu
    obtain ⟨j,_,hj⟩ := hu
    have hn : ⌊b*T i⌋₊ ≤ common F (r i) (exp (-(c*T i))) :=
      le_of_not_gt fun h => he _ h (Nat.sInf_mem ⟨j,hj⟩)
    exact hk.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hi.le)
  obtain ⟨b,h₁,hb⟩ := exists_between hA
  filter_upwards [H.upper hf hr (hp.trans h₁) ((div_lt_iff₀' hpos).mp h₁),
    H.top.eventually (eventually_gt_atTop 0),(Horizon.trial H.top (hp.trans h₁)).eventually_lt_const hb]
    with i he hi hk
  obtain ⟨j,hj,hn⟩ := he
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Nat.sInf_le hn).trans hj)) hi.le) hk

end
end Tidal.Watch.Horizon
