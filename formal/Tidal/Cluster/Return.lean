import Tidal.Streak.Approach
import Tidal.Resolution.Edge
import Tidal.Cluster.Loss
import Tidal.Cluster.Size

open Set Filter Topology Real
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

def event (u : ℕ → Bool) (σ : ℝ) (R s H k M : ℕ) (x : ℝ) :=
  ∃ n ∈ Icc (batch s H) (endAt s H), Streak.side σ n = 1 ∧
    M ≤ digit x (n-1) ∧ largeAt u M n (n+k) x ∧
    Hit u (grid R s H) (target s H) H n (n+(k+1)) x

variable {u : ℕ → Bool} {R s H k M : ℕ} {E : Set ℝ} {σ : ℝ}

theorem excludes (hs : Streak.Sign σ) (r : Room (grid R s H) (target s H) H (s+1))
    (hty : Spelling.tally u k = s) (hf : u k = true) (hH : 2^k < H)
    (hM' : 400000000 ≤ M) (hr : (M+1)^2 ≤ H)
    (hE : ∀ x ∈ E, Point x) (h : ∀ x ∈ E, ¬ event u σ R s H k M x) :
    volume.real E/(16*2^k*(k+1)*(M+1:ℝ)^2)/(log H*log (log H)) ≤
      volume.real (cloud E (batch s H))-volume.real (cloud E (endAt s H)) := by
  obtain ⟨δ,hδ,hσ⟩ : ∃ δ : ℕ, δ ≤ 1 ∧ Streak.side σ δ = 1 := by
    rcases hs with rfl|rfl
    · exact ⟨0,by decide,by norm_num [Streak.side]⟩
    exact ⟨1,le_rfl,by norm_num [Streak.side]⟩
  let N := batch s H
  let L := N/(k+1)+1
  let n := fun i => 2*(N+i*(k+1))+δ
  let f := fun i => volume.real (cloud E i)
  have hM : Antitone f := fun _ _ hi => measureReal_mono (cloud_mono hi) (cloud_finite _ _)
  have ht : 1 ≤ N := (show 1 ≤ H by have := r.large; omega).trans (batch_ge s H)
  have hm : N ≤ L*(k+1) := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le
  have hd : L*(k+1) < 2*N := by
    unfold L
    rw [add_mul,one_mul]
    have hk := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt Nat.lt_two_pow_self) hH
    have hx : H ≤ N := batch_ge s H
    have := Nat.div_mul_le_self N (k+1)
    omega
  have hu (i) (hi : i ≤ L) : n i ≤ endAt s H := by
    change 2*(N+i*(k+1))+δ ≤ (4*s+6)*N
    nlinarith only [hδ,hd,Nat.mul_le_mul_right (k+1) hi,Nat.zero_le (N*s)]
  have hb (i) (hi : i ∈ Finset.range L) :
      share (target s H) H s k / (M+1:ℝ)^2 * volume.real E ≤ f (n i-1) - f (n (i+1)-1) := by
    have he : n i ∈ Icc (batch s H) (endAt s H) :=
      ⟨by change N ≤ 2*(N+i*(k+1))+δ; omega,hu i (Finset.mem_range.mp hi).le⟩
    have hσ' : Streak.side σ (n i) = 1 := by
      unfold n
      rw [Streak.side,pow_add,pow_mul]
      norm_num
      exact hσ
    have heq : n i-1+1 = n i := by unfold n; omega
    refine le_trans ?_ (sub_le_sub_left (hM (show n i-1+1+(k+1) ≤ n (i+1)-1 by
      unfold n; rw [add_mul]; omega)) _)
    apply r.decrease hE hty hf hH.le hM' hr
    intro x hx hd hl hh
    rw [heq] at hl hh
    exact h x hx ⟨_,he,hσ',hd,hl,hh⟩
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub' (fun i => f (n i-1))] at hsum
  refine le_trans ?_ (hsum.trans (sub_le_sub (hM (show N ≤ n 0-1 by unfold n; omega))
    (hM ((Nat.sub_le ..).trans (hu L le_rfl)))))
  have ht' := r.size
  have hl := r.log_pos
  have h' : (N:ℝ)/(k+1:ℝ) ≤ L := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hm)
  have hv : 0 ≤ volume.real E := measureReal_nonneg
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h' (by unfold share; positivity))
  have hp : 0 < (batch s H:ℝ) := by exact_mod_cast ht
  unfold share target N
  rw [pow_succ (log _)]
  apply le_of_eq
  rw [div_div,div_mul_eq_mul_div]
  field_simp

private theorem series {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ᶠ i in atTop, a*Resolution.gauge 2 i ≤ f i - f (i+1)) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply lt_irrefl (2:ℝ)
  apply (Resolution.gauge_sum two_pos).mp
  apply (summable_nat_add_iff N).mp
  refine summable_of_sum_range_le (c := f N/a)
    (fun i => (Resolution.gauge_scale two_pos _).1.le) fun n => ?_
  rw [le_div_iff₀' ha,Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => hN (i+N) (Nat.le_add_left ..)).trans ?_
  simp only [show ∀ i, i+N+1 = i+1+N from fun i => by omega,
    Finset.sum_range_sub' (fun i => f (i+N)),zero_add]
  exact sub_le_self _ (hf _)

/-- Each dyadic batch costs a putative exceptional set a fraction
comparable to 1/(i log i). The disjoint depth ranges telescope. -/
theorem recurring (hM : 400000000 ≤ M) (hR : 1 < R) (s : ℕ) (hs : Streak.Sign σ)
    (hty : Spelling.tally u k = s) (hf : u k = true) :
    ∀ᵐ x ∂phase, ∃ᶠ H in atTop, event u σ R s H k M x := by
  let B := fun j => {x | Point x ∧ ∀ H ≥ j, ¬ event u σ R s H k M x}
  have hz (j) : volume (B j) = 0 := by
    have he : ∀ x ∈ B j, Point x := fun _ h => h.1
    by_contra hh
    have hp : 0 < volume.real (B j) := ENNReal.toReal_pos hh
      (ne_top_of_le_ne_top (cloud_finite _ 0) (measure_mono (covers he 0)))
    apply series (div_pos hp (show (0:ℝ) < 16*2^k*(k+1)*(M+1:ℝ)^2 by positivity))
      (f := fun i => volume.real (cloud (B j) (batch s (2^i)))) (fun i => measureReal_nonneg)
    have ht : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
      tendsto_atTop_mono (fun i => (show i < 2^i from Nat.lt_two_pow_self).le) tendsto_id
    filter_upwards [ht.eventually (room hR s),ht.eventually (eventually_ge_atTop j),
      ht.eventually (iter_top.eventually (eventually_ge_atTop 1)),
      ht.eventually (eventually_gt_atTop (2^k)),
      ht.eventually (eventually_ge_atTop ((M+1)^2))] with i hr hj hl hh hsize
    have hs' : endAt s (2^i) ≤ batch s (2^(i+1)) := by
      rw [endAt,batch,batch,pow_succ (2:ℕ),mul_pow,mul_comm]
      exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    refine le_trans ?_ ((excludes hs hr hty hf hh hM hsize he fun _ hx => hx.2 _ hj).trans
      (sub_le_sub_left (measureReal_mono (μ := volume) (cloud_mono (E := B j) hs') (cloud_finite _ _)) _))
    have hv := logs hl (show 1 ≤ 2^i from one_le_pow₀ (by decide))
    have hb : log (↑((2:ℕ)^i):ℝ) ≤ Resolution.count i := by
      unfold Resolution.count
      push_cast
      rw [log_pow]
      linarith only [mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α := ℝ) i)]
    rw [Resolution.gauge,div_self two_ne_zero,rpow_one,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity)
      (mul_pos (zero_lt_one.trans_le hv) (zero_lt_one.trans_le hl))
      (mul_le_mul hb (log_le_log (zero_lt_one.trans_le hv) hb) (zero_le_one.trans hl)
        (zero_le_one.trans (hv.trans hb)))
  have h : ∀ᵐ x ∂phase, ∀ j, x ∉ B j := by
    refine ae_restrict_of_ae (ae_all_iff.mpr fun j => ae_iff.mpr ?_)
    simpa only [not_not] using! hz j
  filter_upwards [point_ae,h] with x hx hh
  exact frequently_atTop.mpr fun j => Classical.byContradiction fun he =>
    hh j ⟨hx,fun H hH h => he ⟨H,hH,h⟩⟩

end
end Tidal.Cluster
