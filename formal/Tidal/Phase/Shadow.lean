import Tidal.Return.Amplitude
import BianchiIX.Statistics.GaussCoding

open Set Filter Topology BianchiIX
namespace Tidal.Shadow
noncomputable section
open Turn

/-!
Pullbacks for the reciprocal Kasner map. The diameter estimate works
even for an infinite succession of left branches. Summability of errors
is only used to compare the exact phase with observations.
-/

def inv (r x : ℝ) := if r ≤ 1/2 then x/(1+x) else 1/(1+x)

theorem inv_mem (r : ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : inv r x ∈ Icc (0:ℝ) 1 := by
  have := hx.1
  unfold inv
  split <;> exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

def w (x y : ℝ) := 1/((1+x)*(1+y))

theorem slope_inv (r : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    inv r x - inv r y = (if r ≤ 1/2 then (1:ℝ) else -1) * (w x y * (x-y)) := by
  unfold inv w
  split <;> field_simp <;> ring

theorem distance (r : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |inv r x - inv r y| = |x-y| / ((1+x)*(1+y)) := by
  rw [slope_inv r hx hy, abs_mul, abs_mul, abs_of_pos (by unfold w; positivity : 0 < w x y)]
  unfold w
  split <;> simp [div_eq_mul_inv,mul_comm]

theorem short (r : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |inv r x - inv r y| ≤ |x-y| := by
  rw [distance r hx hy]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

theorem shrink (r : ℝ) {x y N : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 < N)
    (hd : |x-y| ≤ 1/N) : |inv r x - inv r y| ≤ 1/(N+1) := by
  have h : 1+|x-y| ≤ (1+x)*(1+y) := by
    have hl : |x-y| ≤ x+y := by rw [abs_le]; constructor <;> linarith
    nlinarith
  rw [distance r hx hy, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(le_div_iff₀ hn).mp hd]

theorem invert {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    kasner r ∈ Ioc (0:ℝ) 1 ∧ inv r (kasner r) = r := by
  have h := hr.1
  have h' := sub_pos.mpr hr.2
  unfold kasner inv
  split
  · rw [min_eq_left ((div_le_div_iff₀ h' h).mpr (by nlinarith))]
    exact ⟨⟨by positivity,(div_le_one h').mpr (by linarith)⟩,by field_simp; ring⟩
  · rw [min_eq_right ((div_le_div_iff₀ h h').mpr (by nlinarith))]
    exact ⟨⟨by positivity,(div_le_one h).mpr (by linarith)⟩,by field_simp; ring⟩

theorem undo {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (r : ℝ) :
    inv r x ∈ Ioo (0:ℝ) 1 ∧ kasner (inv r x) = x ∧ (inv r x < 1/2 ↔ r ≤ 1/2) ∧
    (1/2 < inv r x ↔ 1/2 < r) := by
  have h := hx.1
  have h' := hx.2
  have hn : 0 < 1 + x := by positivity
  unfold inv
  split
  · have hl : x/(1+x) < 1/2 := (div_lt_iff₀ hn).mpr (by linarith)
    refine ⟨⟨by positivity,by linarith⟩,?_,by grind,by grind⟩
    rw [kasner, show 1-x/(1+x) = 1/(1+x) by field_simp; ring,
      show x/(1+x)/(1/(1+x)) = x by field_simp, min_eq_left]
    field_simp
    nlinarith
  · have hl : 1/2 < 1/(1+x) := (lt_div_iff₀ hn).mpr (by linarith)
    refine ⟨⟨by positivity,(div_lt_one hn).mpr (by linarith)⟩,?_,by grind,by grind⟩
    rw [kasner, show 1-1/(1+x) = x/(1+x) by field_simp; ring,
      show x/(1+x)/(1/(1+x)) = x by field_simp, min_eq_right]
    field_simp
    nlinarith

def back (r : ℕ → ℝ) (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | k+1 => fun x => inv (r i) (back r (i+1) k x)

theorem back_mem (r : ℕ → ℝ) (i k : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    back r i k x ∈ Icc (0:ℝ) 1 := by
  induction k generalizing i with
  | zero => exact hx
  | succ k ih => exact inv_mem _ (ih _)

theorem diameter (r : ℕ → ℝ) (i : ℕ) {n k : ℕ} (hn : n ≤ k)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |back r i n x - back r i k y| ≤ 1/(n+1:ℝ) := by
  induction n generalizing k i with
  | zero =>
    have h := back_mem r i k hy
    norm_num [abs_le,back]
    constructor <;> linarith [hx.1,hx.2,h.1,h.2]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.cast_succ,back,back]
      exact shrink _ (back_mem _ _ _ hx).1 (back_mem _ _ _ hy).1 (by positivity) (ih _ (by omega))

theorem cauchy (r : ℕ → ℝ) (i : ℕ) : CauchySeq (fun n => back r i n 0) := by
  apply cauchySeq_of_le_tendsto_0' (fun n : ℕ => 1/(n+1:ℝ))
  · intro n k hn
    rw [Real.dist_eq]
    exact diameter _ _ hn ⟨le_rfl,zero_le_one⟩ ⟨le_rfl,zero_le_one⟩
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

def phase (r : ℕ → ℝ) (i : ℕ) := (cauchySeq_tendsto_of_complete (cauchy r i)).choose

theorem limit (r : ℕ → ℝ) (i : ℕ) :
    Tendsto (fun k => back r i k 0) atTop (𝓝 (phase r i)) :=
  (cauchySeq_tendsto_of_complete (cauchy r i)).choose_spec

theorem closed (r : ℕ → ℝ) (i : ℕ) : phase r i ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (limit r i)
    (Eventually.of_forall fun _ => back_mem _ _ _ ⟨le_rfl,zero_le_one⟩)

theorem recurrence (r : ℕ → ℝ) (i : ℕ) : phase r i = inv (r i) (phase r (i+1)) := by
  have ht : ContinuousAt (inv (r i)) (phase r (i+1)) := by
    have hn : 1 + phase r (i+1) ≠ 0 := by linarith [(closed r (i+1)).1]
    unfold inv
    split
    · exact continuousAt_id.div (continuousAt_const.add continuousAt_id) hn
    · exact continuousAt_const.div (continuousAt_const.add continuousAt_id) hn
  exact tendsto_nhds_unique ((limit r i).comp (tendsto_add_atTop_nat 1)) (ht.tendsto.comp (limit r (i+1)))

theorem measurable {α : Type*} [MeasurableSpace α] {r : α → ℕ → ℝ}
    (hr : ∀ i, Measurable fun a => r a i) (i : ℕ) : Measurable fun a => phase (r a) i := by
  apply measurable_of_tendsto_metrizable (f := fun n a => back (r a) i n 0)
  · intro n
    induction n generalizing i with
    | zero => exact measurable_const
    | succ n ih =>
      simp only [back, inv]
      exact Measurable.ite (measurableSet_le (hr _) measurable_const)
        ((ih _).div (measurable_const.add (ih _))) (measurable_const.div (measurable_const.add (ih _)))
  · exact tendsto_pi_nhds.mpr fun a => limit (r a) i

def defect (r : ℕ → ℝ) (i : ℕ) := r (i+1) - kasner (r i)
def correction (r : ℕ → ℝ) (i : ℕ) := phase r i - r i

/-- A bound on all remaining errors, with no uniform expansion assumption. -/
theorem error {r E : ℕ → ℝ} (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (hE : ∀ i, 0 ≤ E i) (hd : ∀ i, |defect r i| + E (i+1) ≤ E i) (i : ℕ) :
    |correction r i| ≤ E i := by
  have h (i n : ℕ) : |back r i n (r (i+n))-r i| ≤ E i := by
    induction n generalizing i with
    | zero => simpa [back] using hE i
    | succ n ih =>
      rw [back,show i+n.succ = i+1+n by omega]
      have hy := invert (hr i)
      have hb := back_mem r (i+1) n (Ioo_subset_Icc_self (hr (i+1+n)))
      refine (show _ ≤ _ by simpa only [hy.2] using short (r i) hb.1 hy.1.1.le).trans ?_
      have hl := abs_sub_le (back r (i+1) n (r (i+1+n))) (r (i+1)) (kasner (r i))
      have hh := hd i
      unfold defect at hh
      linarith only [hl, ih (i+1), hh]
  have bound (k : ℕ) : |back r i k 0 - r i| ≤ 1/(k+1:ℝ) + E i :=
    (abs_sub_le _ (back r i k (r (i+k))) _).trans
      (add_le_add (diameter _ _ le_rfl ⟨le_rfl,zero_le_one⟩ (Ioo_subset_Icc_self (hr _))) (h i k))
  have hs : Tendsto (fun n : ℕ => 1/(n+1:ℝ) + E i) atTop (𝓝 (0 + E i)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.add_const _
  simpa only [correction,zero_add] using le_of_tendsto_of_tendsto
    (((limit r i).sub_const (r i)).abs) hs (Eventually.of_forall bound)

structure Regular (r : ℕ → ℝ) : Prop where
  observed : ∀ i, r i ∈ Ioo (0:ℝ) 1
  exactPhase : ∀ i, phase r i ∈ Ioo (0:ℝ) 1

theorem regular {r E : ℕ → ℝ} (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (hE : ∀ i, 0 ≤ E i) (hd : ∀ i, |defect r i| + E (i+1) ≤ E i)
    (hg : ∀ i, E i < min (r i) (1-r i)) : Regular r := by
  refine ⟨hr, fun i => ?_⟩
  have hb := error hr hE hd i
  rw [correction,abs_le] at hb
  obtain ⟨h,h'⟩ := lt_min_iff.mp (hg i)
  constructor <;> linarith

variable {r : ℕ → ℝ}

theorem Regular.step (h : Regular r) (i : ℕ) :
    kasner (phase r i) = phase r (i+1) ∧ (phase r i < 1/2 ↔ r i ≤ 1/2) ∧
      (1/2 < phase r i ↔ 1/2 < r i) := by
  rw [recurrence r i]
  exact (undo (h.exactPhase _) _).2

end
end Tidal.Shadow
