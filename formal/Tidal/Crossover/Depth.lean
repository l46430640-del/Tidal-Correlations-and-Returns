import Tidal.Crossover.Margin

open Set Filter Topology Real
namespace Tidal.Crossover
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Choose the depth directly from the length of the base cylinder.
We use the first failed inequality, with no rounding of log (1/ε). -/

def radius (x : ℝ) (k : ℕ) := len x k/size k^4
def floorSize (x : ℝ) (k : ℕ) := len x k/size k^9
def m (ε : ℝ) := -log ε

variable {x y ε : ℝ} {k : ℕ}

theorem radius_pos (x : ℝ) (k : ℕ) : 0 < radius x k :=
  div_pos (len_pos _ _) (pow_pos (size_pos _) _)
theorem floor_pos (x : ℝ) (k : ℕ) : 0 < floorSize x k :=
  div_pos (len_pos _ _) (pow_pos (size_pos _) _)

theorem radius_mono (x : ℝ) : Antitone (radius x) := by
  intro i j hij
  exact div_le_div₀ (len_pos _ _).le ((len_mono x) hij) (pow_pos (size_pos _) _)
    (pow_le_pow_left₀ (size_pos _).le (by unfold size; gcongr) _)

theorem radius_zero (x : ℝ) : Tendsto (radius x) atTop (𝓝 0) := by
  apply squeeze_zero (fun k => (radius_pos _ _).le) _
    (((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp size_top).const_div_atTop (len x 0))
  exact fun k => div_le_div_of_nonneg_right (len_mono x (Nat.zero_le k)) (pow_pos (size_pos _) _).le

theorem stop_exists (x : ℝ) (hε : 0 < ε) : ∃ k, radius x (k+1) < ε :=
  ((radius_zero x).comp (tendsto_add_atTop_nat 1) |>.eventually_lt_const hε).exists

def depth (x ε : ℝ) := if hε : 0 < ε then Nat.find (stop_exists x hε) else 0

theorem stop (x : ℝ) (hε : 0 < ε) : radius x (depth x ε+1) < ε := by
  rw [depth,dif_pos hε]
  exact Nat.find_spec (stop_exists x hε)

theorem fit (x : ℝ) (hε : 0 < ε) (hu : ε ≤ radius x 0) : ε ≤ radius x (depth x ε) := by
  by_cases h : depth x ε = 0
  · rwa [h]
  have hn := Nat.sub_lt (show 0 < depth x ε from Nat.pos_of_ne_zero h) (show 0 < 1 by decide)
  rw [depth,dif_pos hε] at hn ⊢
  have ha := le_of_not_gt (Nat.find_min (stop_exists x hε) hn)
  rwa [Nat.sub_add_cancel (by omega)] at ha

theorem depth_top (x : ℝ) : Tendsto (depth x) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (radius_pos x k)).filter_mono
    nhdsWithin_le_nhds] with ε hε hk
  exact le_of_not_gt fun hn => ((stop x hε).trans hk).not_ge (radius_mono x hn)

theorem floor_le (hx : Point x) (hm : 1/size k^2 ≤ gaussMap^[k] x) (hk : 128 ≤ size k) :
    floorSize x k ≤ radius x (k+1) := by
  have hp := size_pos k
  have ht := Q_pos x k
  have hd : (digits x k : ℝ) ≤ size k^2 := by
    have he := one_div_le_one_div_of_le (by positivity) hm
    rw [hx.reciprocal,one_div_one_div,← hx.nat_digit] at he
    exact le_trans (le_add_of_nonneg_right (hx.iter (k+1)).1.1.le) he
  have hq : Q x (k+1) ≤ 2*size k^2*Q x k := by
    refine (Q_step _ _).2.trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht.le
  have hb : size (k+1) ≤ 2*size k := by rw [size_succ]; linarith
  unfold floorSize radius
  have hp' := size_pos (k+1)
  have ht' := Q_pos x (k+1)
  refine (div_le_div_of_nonneg_right (len_bounds _ _).2 (by positivity)).trans
    (le_trans ?_ (div_le_div_of_nonneg_right (len_bounds _ _).1 (by positivity)))
  field_simp
  calc
    _ ≤ 2 * (2*size k^2*Q x k)^2 * (2*size k)^4 := by gcongr
    _ = 128 * (Q x k^2*size k^8) := by ring
    _ ≤ size k * (Q x k^2*size k^8) := by gcongr
    _ = _ := by ring

def Bits (x y : ℝ) (k : ℕ) := ∀ i < k, bit (gaussMap^[i] x) = bit (gaussMap^[i] y)

structure Scale (x ε : ℝ) (k : ℕ) : Prop where
  pos : 0 < ε
  small : ε ≤ radius x k
  large : floorSize x k ≤ ε

structure Base (x : ℝ) : Prop where
  typical : Typical x
  safe : ∀ᶠ k in atTop, ∀ j ≤ k, Margin x j (1/size k^2)

theorem base_ae : ∀ᵐ x ∂phase, Base x :=
  (typical_ae.and margin_ae).mono fun _ h => ⟨h.1,h.2⟩

theorem Base.scale (hx : Base x) : ∀ᶠ ε in 𝓝[>] 0, Scale x ε (depth x ε) := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (radius_pos x 0)).filter_mono
    nhdsWithin_le_nhds,(depth_top x).eventually hx.safe,
    (size_top.comp (depth_top x)).eventually (eventually_ge_atTop 128)] with ε hε hk ha hb
  exact ⟨hε,fit _ hε hk.le,(floor_le hx.typical.1 (ha _ le_rfl).1 hb).trans (stop _ hε).le⟩

theorem Base.prefix (hx : Base x) (A : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ y, Point y → |x-y| ≤ A*ε →
      Agree (depth x ε) x y ∧ Bits x y (depth x ε+1) := by
  filter_upwards [hx.scale,(depth_top x).eventually hx.safe,
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (size_top.comp (depth_top x))).eventually
      (eventually_gt_atTop (2*A))] with ε hs ha hb y hy hd
  let k := depth x ε
  have hp := size_pos k
  have hl := len_pos x k
  have hb' : 2*A < size k^2 := hb
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hs.pos
  have h0 : |x-y| < len x k/2*(1/size k^2) := by
    refine (hd.trans (mul_le_mul_of_nonneg_left hs.small hA)).trans_lt ?_
    change A*(len x k/size k^4) < _
    field_simp
    linarith
  have hu (j : ℕ) (hj : j ≤ k) := (ha j hj).stable hx.typical.1 hy (by positivity)
    (h0.trans_le (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (len_mono x hj) (by norm_num)) (by positivity)))
  exact ⟨(hu k le_rfl).1, fun j hj => (hu j (Nat.le_of_lt_succ hj)).2⟩

theorem log_size_pos (k : ℕ) : 0 < log (size k) :=
  log_pos (one_lt_two.trans_le (size_le k))

theorem Scale.bounds (hs : Scale x ε k) :
    -log (len x k)+4*log (size k) ≤ m ε ∧ m ε ≤ -log (len x k)+9*log (size k) := by
  have h1 := log_le_log hs.pos hs.small
  have h2 := log_le_log (floor_pos x k) hs.large
  unfold radius at h1
  unfold floorSize at h2
  rw [log_div (len_pos _ _).ne' (pow_ne_zero _ (size_pos _).ne'),log_pow] at h1 h2
  push_cast at h1 h2
  unfold m
  constructor <;> linarith

theorem Scale.clock (hs : Scale x ε k) :
    2*log (Q x k)+4*log (size k) ≤ m ε ∧ m ε ≤ 2*log (Q x k)+10*log (size k) := by
  constructor <;> linarith [(log_len x k).1,(log_len x k).2,hs.bounds.1,hs.bounds.2,
    log_le_log (by norm_num) (size_le k)]

theorem log_size_zero : Tendsto (fun k : ℕ => log (size k)/k) atTop (𝓝 0) := by
  have hl := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp size_top).div
    (tendsto_natCast_div_add_atTop (2:ℝ)) one_ne_zero
  rw [zero_div] at hl
  apply hl.congr
  intro k
  change log (size k)/size k / ((k:ℝ)/size k) = _
  rw [div_div_div_cancel_right₀ (size_pos k).ne']

theorem Base.rate (hx : Base x) :
    Tendsto (fun ε => m ε/depth x ε) (𝓝[>] 0) (𝓝 h) := by
  have ht (C : ℝ) := (hx.typical.information.add (log_size_zero.const_mul C)).comp (depth_top x)
  simp only [mul_zero,add_zero,Function.comp_def,← mul_div_assoc,← add_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht 4) (ht 9)
  · exact hx.scale.mono fun _ h => div_le_div_of_nonneg_right h.bounds.1 (by positivity)
  exact hx.scale.mono fun _ h => div_le_div_of_nonneg_right h.bounds.2 (by positivity)

theorem m_top : Tendsto m (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero

theorem Base.asymptotic (hx : Base x) :
    Tendsto (fun ε => depth x ε/(m ε/h)) (𝓝[>] 0) (𝓝 1) := by
  have hl := hx.rate.inv₀ hpos.ne' |>.mul_const h
  rw [inv_mul_cancel₀ hpos.ne'] at hl
  apply hl.congr
  intro ε
  rw [div_div_eq_mul_div,inv_div,div_mul_eq_mul_div]

theorem same_Q (ha : Agree k x y) : Q x k = Q y k := by
  suffices gaussDenoms (digits x) k = gaussDenoms (digits y) k from congrArg Prod.fst this
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gaussDenoms,gaussDenoms,ih (ha.mono (Nat.le_succ _)),ha k (Nat.lt_succ_self _)]

def span (B : ℝ) (k : ℕ) := ⌈B*log (size k)⌉₊

theorem span_bounds {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    B*log (size k) ≤ span B k ∧ (span B k:ℝ) < B*log (size k)+1 :=
  ⟨Nat.le_ceil _,Nat.ceil_lt_add_one (mul_nonneg hB (log_size_pos _).le)⟩

theorem span_small {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun k : ℕ => (span B k:ℝ)/k) atTop (𝓝 0) := by
  have hl := (log_size_zero.const_mul B).add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [mul_zero,add_zero] at hl
  apply squeeze_zero (fun _ => by positivity) _ hl
  intro k
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (span_bounds hB k).2.le (by positivity)

def First (P : ℕ → Prop) (n : ℕ) := P n ∧ ∀ i < n, ¬P i

theorem first_of_bound {P : ℕ → Prop} {a b : ℕ}
    (ha : ∀ i < a, ¬P i) (hb : ∃ i ≤ b, P i) :
    ∃ i ∈ Icc a b, First P i := by
  obtain ⟨i,hi,hp⟩ := hb
  have hex : ∃ j, P j := ⟨i,hp⟩
  exact ⟨Nat.find hex,⟨le_of_not_gt fun h => ha _ h (Nat.find_spec hex),
    (Nat.find_min' hex hp).trans hi⟩,Nat.find_spec hex,fun _ => Nat.find_min hex⟩

theorem Scale.forecast (hs : Scale x ε k) :
    ∃ a ∈ Icc k (k+2*span (5/log 2) k), First (fun i => 1 ≤ ε*Q x i^2) a := by
  have he (i : ℕ) : 1 ≤ ε*Q x i^2 ↔ m ε ≤ 2*log (Q x i) := by
    have hp := hs.pos
    have hq := Q_pos x i
    rw [← Real.log_le_log_iff one_pos (by positivity),log_mul hp.ne' (by positivity),
      log_pow,log_one]
    push_cast
    unfold m
    constructor <;> intro <;> linarith
  apply first_of_bound
  · intro i hi
    rw [he]
    linarith [hs.clock.1,log_size_pos k,log_le_log (Q_pos x i) (Q_mono x hi.le)]
  refine ⟨_,le_rfl,(he _).mpr ?_⟩
  let n := span (5/log 2) k
  have h0 := log_two_pos
  have h1 := (span_bounds (by positivity : 0 ≤ 5/log 2) k).1
  rw [div_mul_eq_mul_div,div_le_iff₀ h0] at h1
  have h2 := log_le_log (mul_pos (pow_pos (by norm_num) n) (Q_pos x k)) (Q_growth x k n)
  rw [log_mul (by positivity) (Q_pos _ _).ne',log_pow] at h2
  unfold n at h2
  linarith only [h1,h2,hs.clock.2]

end
end Tidal.Crossover
