import Tidal.Ranks.Uniform

open Set Filter Topology Real
namespace Tidal.Ranks
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

/-! Joint distribution of a digit and the following phase. Peel off
one branch at a time from the invariant probability; no infinite
sum or exchange of limits is needed. -/

def tails (k : ℕ) (t : ℝ) := {x | k ≤ digit x 0 ∧ gaussMap x < t}
def branch (k : ℕ) (t : ℝ) := {x | k = digit x 0 ∧ gaussMap x < t}

theorem mtails (k : ℕ) (t : ℝ) : MeasurableSet (tails k t) :=
  (measurableSet_le measurable_const (mdigit 0)).inter (measurableSet_lt measurable_gaussMap
    measurable_const)
theorem mbranch (k : ℕ) (t : ℝ) : MeasurableSet (branch k t) :=
  (measurableSet_eq_fun measurable_const (mdigit 0)).inter (measurableSet_lt measurable_gaussMap
    measurable_const)

variable {a b x t : ℝ} {k : ℕ}

theorem split_tail (k : ℕ) (t : ℝ) :
    gaussMeasure.real (tails (k+1) t) + gaussMeasure.real (branch k t) =
      gaussMeasure.real (tails k t) := by
  have hd : Disjoint (tails (k+1) t) (branch k t) :=
    disjoint_left.mpr fun _ h h' => (Nat.ne_of_lt h.1) h'.1
  rw [← measureReal_union hd (mbranch ..)]
  congr 1
  ext x
  simp only [tails,branch,mem_union,mem_ofPred_eq]
  constructor
  · rintro (⟨h,he⟩|⟨h,he⟩) <;> exact ⟨by omega,he⟩
  rintro ⟨h,he⟩
  exact (lt_or_eq_of_le h).imp (fun ht => ⟨ht,he⟩) (fun ht => ⟨ht,he⟩)

theorem point_gauss : ∀ᵐ x ∂gaussMeasure, Point x :=
  ae_gaussMeasure_mem_unit.and ae_gaussMeasure_irrational

theorem digit_decomp (hx : Point x) :
    1 ≤ digit x 0 ∧ gaussMap x ∈ Ioo (0:ℝ) 1 ∧ 1/x = digit x 0 + gaussMap x := by
  exact ⟨by rw [← hx.nat_digit]; exact (digits x 0).pos,(hx.iter 1).1,hx.reciprocal 0⟩

theorem branch_iff (hx : Point x) (hk : 0 < k) (ht : t ∈ Ioc (0:ℝ) 1) :
    x ∈ branch k t ↔ x ∈ Ioo (1/(k+t)) (1/(k:ℝ)) := by
  have hx' := hx.1.1
  have h0 := ht.1
  obtain ⟨_,⟨ha,hb⟩,he⟩ := digit_decomp hx
  have hh : (0:ℝ) < k := by exact_mod_cast hk
  rw [mem_Ioo,one_div_lt (by positivity) hx',lt_one_div hx' hh,he]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨by linarith,by linarith⟩
  rintro ⟨h1,h2⟩
  have hi : k = digit x 0 := by
    have hu : (k:ℝ) < digit x 0+1 := by linarith
    have hl : (digit x 0:ℝ) < k+1 := by linarith [ht.2]
    exact Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast hu))
      (Nat.le_of_lt_succ (by exact_mod_cast hl))
  subst k
  exact ⟨rfl,by linarith⟩

theorem interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaussMeasure.real (Ioo a b) = (log (1+b)-log (1+a))/log 2 := by
  rw [measureReal_def,gaussMeasure_Ioo ha hab hb,ENNReal.toReal_ofReal]
  exact div_nonneg (sub_nonneg.mpr (log_le_log (by positivity) (by linarith))) log_two_pos.le

theorem branch_law (hk : 0 < k) (ht : t ∈ Ioc (0:ℝ) 1) :
    gaussMeasure.real (branch k t) =
      ((log (k+t)-log k) - (log ((k:ℝ)+1+t)-log ((k:ℝ)+1)))/log 2 := by
  have he : branch k t =ᵐ[gaussMeasure] Ioo (1/(k+t)) (1/(k:ℝ)) :=
    point_gauss.mono fun _ hx => propext (branch_iff hx hk ht)
  have hp : 0 < (k:ℝ) := by positivity
  have ht' := ht.1
  rw [measureReal_congr he,interval (by positivity)
    (one_div_le_one_div_of_le hp (by linarith))
    ((div_le_one hp).mpr (by exact_mod_cast hk)),
    show 1+1/(k:ℝ) = ((k:ℝ)+1)/k by field_simp,
    show 1+1/(k+t) = ((k:ℝ)+1+t)/(k+t) by field_simp; ring,
    log_div (by positivity) hp.ne',log_div (by positivity) (by positivity)]
  ring_nf

theorem tails_law (hk : 1 ≤ k) (ht : t ∈ Ioc (0:ℝ) 1) :
    gaussMeasure.real (tails k t) = (log (k+t)-log k)/log 2 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have he : tails 1 t =ᵐ[gaussMeasure] gaussMap ⁻¹' Ioo 0 t := by
      filter_upwards [point_gauss] with x hx
      obtain ⟨h1,h2,_⟩ := digit_decomp hx
      exact propext ⟨fun h => ⟨h2.1,h.2⟩,fun h => ⟨h1,h.2⟩⟩
    rw [measureReal_congr he,measureReal_def,measurePreserving_gaussMap.measure_preimage
      measurableSet_Ioo.nullMeasurableSet,← measureReal_def,interval le_rfl ht.1.le ht.2,
      add_zero,Nat.cast_one]
  | succ k hk ih =>
    have he := split_tail k t
    rw [ih,branch_law hk ht,sub_div] at he
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem digit_iff (hx : Point x) (hk : 0 < k) :
    k ≤ digit x 0 ↔ x < 1/(k:ℝ) := by
  obtain ⟨_,⟨ha,hb⟩,he⟩ := digit_decomp hx
  rw [lt_one_div hx.1.1 (by positivity),he]
  constructor
  · intro h
    exact (Nat.cast_le.mpr h).trans_lt (lt_add_of_pos_right _ ha)
  intro h
  exact Nat.le_of_lt_succ (by
    have : (k:ℝ) < digit x 0+1 := by linarith
    exact_mod_cast this)

def between (k : ℕ) (a b : ℝ) := {x | k ≤ digit x 0 ∧ gaussMap x ∈ Ioo a b}

theorem between_law (hk : 1 ≤ k) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    gaussMeasure.real (between k a b) = log ((k+b)/(k+a))/log 2 := by
  have he : between k a b =ᵐ[gaussMeasure] (tails k b \ tails k a : Set ℝ) := by
    filter_upwards [measurePreserving_gaussMap.quasiMeasurePreserving.ae (off a)] with x hx
    refine propext ⟨fun h => ⟨⟨h.1,h.2.2⟩,fun hh => h.2.1.not_gt hh.2⟩,
      fun h => ⟨h.1.1,?_,h.1.2⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt fun hu => h.2 ⟨h.1.1,hu⟩) hx.symm
  have hs : tails k a ⊆ tails k b := fun _ h => ⟨h.1,h.2.trans hab⟩
  rw [measureReal_congr he,measureReal_sdiff hs (mtails ..),
    tails_law hk ⟨ha.trans hab,hb⟩,tails_law hk ⟨ha,hab.le.trans hb⟩,
    log_div (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)]
  ring

def ones := {x | x < median ∧ gaussMap x < median}
def memory := log ((2+√2)/3)/log 2
def marked := between 2 (1/2) 1
def share := log (6/5)/log 2

theorem median_inside : median ∈ Ioo (0:ℝ) 1 := by
  have ha : 1 < √(2:ℝ) := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hb : √(2:ℝ) < 2 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold median
  constructor <;> linarith

theorem ones_iff (hx : Point x) : x ∈ ones ↔ x ∈ tails 3 median := by
  obtain ⟨_,_,he⟩ := digit_decomp hx
  have ha := median_inside
  have h0 := hx.1.1
  have hm : 1/median = 2+median :=
    (div_eq_iff ha.1.ne').mpr (by unfold median; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
  have hh : x < median ↔ 2+median < digit x 0 + gaussMap x := by
    rw [← he,← hm,one_div_lt_one_div ha.1 h0]
  constructor
  · rintro ⟨h1,h2⟩
    have hu : (2:ℝ) < digit x 0 := by linarith [hh.mp h1]
    exact ⟨by exact_mod_cast hu,h2⟩
  rintro ⟨h1,h2⟩
  have hu : (3:ℝ) ≤ digit x 0 := by exact_mod_cast h1
  exact ⟨hh.mpr (by linarith [ha.2,show 0 < gaussMap x from (hx.iter 1).1.1]),h2⟩

theorem ones_probability : gaussMeasure.real ones = memory := by
  have he : ones =ᵐ[gaussMeasure] tails 3 median := point_gauss.mono fun _ h => propext (ones_iff h)
  rw [measureReal_congr he,
    tails_law (by decide) ⟨median_inside.1,median_inside.2.le⟩,memory,
    log_div (by positivity) (by norm_num)]
  norm_num [median]
  ring_nf

theorem marked_probability : gaussMeasure.real marked = share := by
  rw [marked,between_law (by decide) (by norm_num) (by norm_num) le_rfl,share]
  norm_num

theorem deficit : memory < 1/4 := by
  have he : √(2:ℝ) < 3/2 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs : (2+√(2:ℝ))/3 < 7/6 := by linarith
  have hu := log_lt_log (by positivity) hs
  have hv := log_lt_log (by positivity) (by norm_num : (7/6:ℝ)^4 < 2)
  rw [log_pow] at hv
  norm_num at hv
  rw [memory,div_lt_iff₀ log_two_pos]
  linarith

end
end Tidal.Ranks
