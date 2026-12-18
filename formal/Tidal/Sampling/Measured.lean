import Tidal.Sampling.Information

open Set Filter Topology Real
namespace Tidal.Sampling
noncomputable section
open BianchiIX Entropy Deviation MeasureTheory
open scoped Classical ENNReal

/-! Sliding windows require exactly N+k-1 counts, hence N+k marks.
No padding, inversion of the phase or other information about the
observer is used. -/

open Crossover

variable {k i j N : ℕ} {x y t δ : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

def block (k : ℕ) (r : ℕ → ℕ) (i : ℕ) (j : Fin k) := r (i+j.val)

def measured (r s : ℕ → ℕ) (N k : ℕ) := information N (block k r) (block k s) / reach N k

theorem same_block (hx : Point x) (k i j : ℕ) :
    block k (digit x) i = block k (digit x) j ↔ column x k i = column x k j := by
  have he (i a : ℕ) : (digits (gaussMap^[i] x) a : ℕ) = digit x (i+a) := by
    rw [(hx.iter i).nat_digit,digit,digit,add_comm i a,Function.iterate_add_apply]
  rw [column,column,← same_word]
  constructor
  · intro h a ha
    apply Subtype.ext
    exact (he i a).trans ((congrFun h ⟨a,ha⟩).trans (he j a).symm)
  intro h
  funext a
  rw [block,block,← he,← he,h _ a.isLt]

theorem measured_eq (hx : Point x) (hy : Point y) (N k : ℕ) :
    measured (digit x) (digit y) N k = read x y N k := by
  unfold measured read information empirical
  rw [same_total N _ _ (same_block hx k),same_total N _ _ (same_block hy k)]
  have he := same_total N (fun i => (block k (digit x) i,block k (digit y) i))
    (fun i => (column x k i,column y k i)) (fun i j => by
      simp only [Prod.mk.injEq,same_block hx,same_block hy])
  rw [he]

theorem local_total {α : Type} {f g : ℕ → α} (he : ∀ i < N, f i = g i) :
    total N f = total N g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [surprise,surprise,he i (Finset.mem_range.mp hi)]
  congr 2
  exact Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj)]

theorem local_measurement {r s r' s' : ℕ → ℕ}
    (hr : ∀ j, j+1 < N+k → r j = r' j) (hs : ∀ j, j+1 < N+k → s j = s' j) :
    measured r s N k = measured r' s' N k := by
  have ha (i) (hi : i < N) : block k r i = block k r' i :=
    funext fun j => hr _ (by omega)
  have hb (i) (hi : i < N) : block k s i = block k s' i :=
    funext fun j => hs _ (by omega)
  unfold measured information empirical
  rw [local_total ha,local_total hb,local_total (N := N)
    (f := fun i => (block k r i,block k s i)) (g := fun i => (block k r' i,block k s' i))
    (fun i hi => Prod.ext (ha i hi) (hb i hi))]

theorem end_effect (hn : 0 < N) (hk : 0 < k) (ht : 0 ≤ t) :
    |curve N k (2*ramp t N) - curve N k (2*ramp t (N+k))| ≤ log N/N := by
  have hp : (0:ℝ) < N := by positivity
  have hq : (0:ℝ) < N+k := by positivity
  by_cases he : log N ≤ k*h
  · simp only [curve,no_contrast hk he,mul_zero,sub_zero,sub_self,abs_zero]
    exact div_nonneg (log_nat_nonneg _) hp.le
  have hl : (k:ℝ) ≤ log N := (le_mul_of_one_le_right
    (Nat.cast_nonneg k) speed).trans (not_le.mp he).le
  apply (curve_lip ..).trans
  rw [ramp,ramp,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),
    mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),Nat.cast_add]
  rcases le_total ((N:ℝ)+k) t with hu|hu
  · rw [max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (by linarith))),
      max_eq_right (sub_nonpos.mpr ((one_le_div hq).mpr hu)),sub_self,abs_zero]
    exact div_nonneg (log_nat_nonneg _) hp.le
  refine (abs_max_sub_max_le_abs ..).trans (le_trans ?_ (div_le_div_of_nonneg_right hl hp.le))
  rw [sub_sub_sub_cancel_left,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (div_le_div_of_nonneg_left ht hp (le_add_of_nonneg_right (by positivity))))]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg k)]

theorem last (hd : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ N ≥ K, ∀ k ≥ K, ∀ t ≥ 0,
      |curve N k (2*ramp t N) - curve N k (2*ramp t (N+k))| < δ := by
  have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((hh.eventually_lt_const hd).and (eventually_gt_atTop (0:ℕ)))
  exact ⟨K,(hK _ le_rfl).2,fun N hn k hk _ ht =>
    (end_effect (hK _ hn).2 (hK _ hk).2 ht).trans_lt (hK N hn).1⟩

/-- At a cutoff with n marks there are n-k complete starts.
This holds at once for every k with sufficiently many starts and
sufficiently many letters per block. In the saturated region we
may also use any other block size with the same contrast. -/
theorem stopping {ι : Type*} {f : Filter ι} {e : ι → ℝ} {z r : ℝ}
    {n : ι → ℕ} (h : Track x Y D) (hx : Ordinary (x,z))
    (he : Tendsto e f (𝓝[D] 0))
    (hr : Tendsto (fun i => 2*ramp (horizon (e i)) (n i)) f (𝓝 r)) (hd : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ i in f, ∀ N ≥ K, ∀ k ≥ K, N+k = n i →
      ∀ j ≥ K, contrast N j = contrast N k →
      |read x (Y (e i)) N j - curve N k r| < δ := by
  have hp : 0 < δ/3 := by positivity
  obtain ⟨A,hA⟩ := transition h hx hp
  obtain ⟨J,_,hJ⟩ := last hp
  refine ⟨max A J,?_⟩
  filter_upwards [he.eventually hA,Metric.tendsto_nhds.mp hr _ hp,
    he.eventually ((horizon_top.eventually (eventually_ge_atTop 0)).filter_mono
      (nhdsWithin_mono 0 h.positive))] with i ha hb hc N hN k hk hn j hj heq
  have ht := hJ N (by omega) k (by omega) _ hc
  rw [hn] at ht
  rw [Real.dist_eq] at hb
  apply (abs_sub_le _ (curve N k (2*ramp (horizon (e i)) N)) _).trans_lt
  have hu := (abs_sub_le (curve N k (2*ramp (horizon (e i)) N))
    (curve N k (2*ramp (horizon (e i)) (n i))) (curve N k r)).trans
      (add_le_add ht.le ((curve_lip ..).trans hb.le))
  have hm := ha N (by omega) j (by omega)
  rw [curve,heq,← curve] at hm
  linarith only [hu,hm]

end
end Tidal.Sampling
