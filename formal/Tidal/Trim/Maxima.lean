import Tidal.Trim.Variance

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! The same tail bound controls the second largest digit on one
record and the smaller of the two maxima on a pair of records. -/

variable {A : Set ℝ} {n B : ℕ} {x : ℝ}

structure History (n : ℕ) (A : Set ℝ) : Prop where
  meas : MeasurableSet A
  fixed : ∀ x y, Point x → Point y → Agree n x y → (x ∈ A ↔ y ∈ A)

theorem History.next (ha : History n A) (k : ℕ) :
    phase.real A*(1/(k+1:ℝ)) ≤ phase.real (A ∩ hit n k) ∧
    phase.real (A ∩ hit n k) ≤ phase.real A*(2/(k+1:ℝ)) := by
  have hp : Past n (A.indicator (fun _ => (1:ℝ))) := by
    intro x y hx hy h
    simp only [indicator,ha.fixed x y hx hy h]
  have hv := conditional_hit hp ((integrable_const _).indicator ha.meas) k
  have h1 : (fun x => A.indicator (fun _ => (1:ℝ)) x * event n k x) =
      (A ∩ hit n k).indicator 1 := by
    ext x
    by_cases h : x ∈ A <;> by_cases h' : x ∈ hit n k <;> simp [event,h,h']
  have h2 : (fun x => A.indicator (fun _ => (1:ℝ)) x * chance x n k) =
      A.indicator (fun x => chance x n k) := by
    ext x
    by_cases h : x ∈ A <;> simp [h]
  rw [h1,h2,integral_indicator_one (ha.meas.inter (mhit ..)),integral_indicator ha.meas] at hv
  have hi := int_chance (f := fun _ => 1) (integrable_const _) n k
  simp only [one_mul] at hi
  rw [hv,← smul_eq_mul,← smul_eq_mul,← setIntegral_const,← setIntegral_const]
  exact ⟨integral_mono (integrableOn_const (measure_ne_top _ _)) hi.integrableOn fun _ =>
    (chance_range ..).1,integral_mono hi.integrableOn (integrableOn_const (measure_ne_top _ _))
      fun _ => (chance_range ..).2⟩

def big (n B : ℕ) := {x | ∃ i < n, B < digit x i}
def twice (n B : ℕ) := {x | ∃ j < n, x ∈ big j B ∧ B < digit x j}

theorem big_succ (n B : ℕ) : big (n+1) B = big n B ∪ hit n B := by
  ext x
  change (∃ i < n+1, B < digit x i) ↔ (∃ i < n, B < digit x i) ∨ B+1 ≤ digit x n
  exact ⟨fun ⟨i,hi,he⟩ => if h : i = n then Or.inr (by rwa [← h]) else
    Or.inl ⟨i,by omega,he⟩,by rintro (⟨i,hi,h⟩|h); exact ⟨i,by omega,h⟩; exact ⟨n,by omega,h⟩⟩

theorem twice_succ (n B : ℕ) : twice (n+1) B = twice n B ∪ (big n B ∩ hit n B) := by
  ext x
  constructor
  · rintro ⟨j,hj,h,h'⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|he
    · exact Or.inl ⟨j,he,h,h'⟩
    subst j; exact Or.inr ⟨h,h'⟩
  rintro (⟨j,hj,h⟩|⟨h,h'⟩)
  · exact ⟨j,by omega,h⟩
  exact ⟨n,by omega,h,h'⟩

theorem big_past (n B : ℕ) : History n (big n B) := by
  constructor
  · induction n with
    | zero => simp [big]
    | succ n ih => rw [big_succ]; exact ih.union (mhit ..)
  intro x y hx hy ha
  have he (i) (hi : i < n) : digit x i = digit y i := by
    rw [← hx.nat_digit,← hy.nat_digit,ha i hi]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,by rwa [← he i hi]⟩,fun ⟨i,hi,h⟩ => ⟨i,hi,by rwa [he i hi]⟩⟩

theorem big_le (n B : ℕ) : phase.real (big n B) ≤ n*(2/(B+1:ℝ)) := by
  induction n with
  | zero => simp [big]
  | succ n ih =>
    rw [big_succ,Nat.cast_succ,add_mul,one_mul]
    exact (measureReal_union_le ..).trans (add_le_add ih (probability ..))

theorem twice_le (n B : ℕ) : phase.real (twice n B) ≤ (n*(2/(B+1:ℝ)))^2 := by
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    rw [twice_succ,Nat.cast_succ]
    have hu := ((big_past n B).next B).2.trans (mul_le_mul_of_nonneg_right
      (big_le n B) (by positivity))
    refine (measureReal_union_le ..).trans ((add_le_add ih hu).trans ?_)
    nlinarith [sq_nonneg (2/(B+1:ℝ)),mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (sq_nonneg (2/(B+1:ℝ)))]

theorem both_le (n B : ℕ) : area.real (big n B ×ˢ big n B) ≤ (n*(2/(B+1:ℝ)))^2 := by
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,← sq]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (big_le ..) _

def peak (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak x n) (digit x n)
def raw (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, (digit x i:ℝ)
def rest (x : ℝ) (n : ℕ) := raw x n-peak x n
def smaller (p : Pair) (n : ℕ) := min (peak p.1 n:ℝ) (peak p.2 n)

theorem peak_mono (x : ℝ) : Monotone (peak x) :=
  monotone_nat_of_le_succ fun n => by rw [peak]; exact le_max_left ..

theorem raw_succ (x : ℝ) (n : ℕ) : raw x (n+1) = raw x n + digit x n :=
  Finset.sum_range_succ ..

theorem raw_mono (x : ℝ) : Monotone (raw x) :=
  monotone_nat_of_le_succ fun n => by rw [raw_succ]; simp

theorem rest_succ (x : ℝ) (n : ℕ) : rest x (n+1) = rest x n + min (peak x n:ℝ) (digit x n) := by
  rw [rest,rest,raw_succ,peak,Nat.cast_max]
  linarith only [min_add_max (peak x n:ℝ) (digit x n)]

theorem rest_mono (x : ℝ) : Monotone (rest x) :=
  monotone_nat_of_le_succ fun n => by rw [rest_succ]; exact le_add_of_nonneg_right (by positivity)

theorem smaller_mono (p : Pair) : Monotone (smaller p) :=
  fun _ _ h => min_le_min (Nat.cast_le.mpr (peak_mono _ h)) (Nat.cast_le.mpr (peak_mono _ h))

theorem peak_big (x : ℝ) (n B : ℕ) : x ∈ big n B ↔ B < peak x n := by
  induction n with
  | zero => simp [big,peak]
  | succ n ih => rw [big_succ,peak,mem_union,ih,lt_max_iff]; rfl

theorem cap_rest (h : x ∉ twice n B) :
    clipped x n B = rest x n + min (peak x n:ℝ) B := by
  induction n with
  | zero => simp [clipped,rest,raw,peak]
  | succ n ih =>
    rw [twice_succ,mem_union,not_or] at h
    rw [clipped,Finset.sum_range_succ,← clipped,ih h.1,rest_succ,peak,Nat.cast_max,cap]
    rcases le_total (peak x n) (digit x n) with hh|hh
    · have he : peak x n ≤ B := le_of_not_gt fun ht =>
        h.2 ⟨(peak_big ..).mpr ht, ht.trans_le hh⟩
      rw [max_eq_right (Nat.cast_le.mpr hh),min_eq_left (Nat.cast_le.mpr hh),
        min_eq_left (Nat.cast_le.mpr he)]
    have he : digit x n ≤ B := le_of_not_gt fun ht =>
      h.2 ⟨(peak_big ..).mpr (ht.trans_le hh),ht⟩
    rw [max_eq_left (Nat.cast_le.mpr hh),min_eq_right (Nat.cast_le.mpr hh),
      min_eq_left (Nat.cast_le.mpr he),add_right_comm]

theorem discrepancy (h : x ∉ twice n B) :
    |rest x n-clipped x n B| ≤ B := by
  rw [cap_rest h,sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
  exact min_le_right ..

structure Scheme (m B : ℕ → ℕ) : Prop where
  top : Tendsto m atTop atTop
  thin : Summable (fun j => 1/(m j:ℝ))
  rate : Tendsto (fun j => log ((B j:ℝ)+1)/log (m j)) atTop (𝓝 1)
  cost : Tendsto (fun j => B j/normFactor (m j)) atTop (𝓝 0)
  variance : Summable (fun j => m j*(B j:ℝ)/(normFactor (m j))^2)
  tail : Summable (fun j => (m j*(2/((B j:ℝ)+1)))^2)

variable {m B : ℕ → ℕ}

theorem Scheme.trimmed (h : Scheme m B) :
    ∀ᵐ x ∂phase, Tendsto (fun j => rest x (m j)/normFactor (m j)) atTop (𝓝 density) := by
  have hh (j : ℕ) : phase (twice (m j) (B j)) ≤ ENNReal.ofReal ((m j*(2/((B j:ℝ)+1)))^2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top phase _)]
    exact ENNReal.ofReal_le_ofReal (twice_le ..)
  have hp := (h.top.eventually (eventually_gt_atTop 1)).mono fun _ h' => nLarge h'
  have hv := noise_vanish (m := m) (B := B) h.variance hp (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [varying h.top h.thin h.rate hv,bc h.tail (Eventually.of_forall hh)] with x hx hy
  have hl := hx.sub h.cost
  have hu := hx.add h.cost
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu <;>
    filter_upwards [hp,hy] with j hj he
  · rw [← sub_div,div_le_div_iff_of_pos_right hj]
    linarith [(abs_le.mp (discrepancy he)).1]
  rw [← add_div,div_le_div_iff_of_pos_right hj]
  linarith [(abs_le.mp (discrepancy he)).2]

theorem Scheme.pair (h : Scheme m B) :
    ∀ᵐ p ∂area, Tendsto (fun j => smaller p (m j)/normFactor (m j)) atTop (𝓝 0) := by
  have hh (j : ℕ) : area (big (m j) (B j) ×ˢ big (m j) (B j)) ≤
      ENNReal.ofReal ((m j*(2/((B j:ℝ)+1)))^2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top area _)]
    exact ENNReal.ofReal_le_ofReal (both_le ..)
  have hp := (h.top.eventually (eventually_gt_atTop 1)).mono fun _ h' => nLarge h'
  filter_upwards [bc h.tail (Eventually.of_forall hh)] with p hx
  apply squeeze_zero' _ _ h.cost
  · filter_upwards [hp] with j hj
    unfold smaller
    positivity
  filter_upwards [hx,hp] with j hj hf
  rw [div_le_div_iff_of_pos_right hf]
  apply le_of_not_gt
  intro hq
  rw [smaller,lt_min_iff,Nat.cast_lt,Nat.cast_lt] at hq
  exact hj ⟨(peak_big ..).mpr hq.1,(peak_big ..).mpr hq.2⟩

end
end Tidal.Trim
