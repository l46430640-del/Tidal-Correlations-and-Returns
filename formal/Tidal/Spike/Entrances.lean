import Tidal.Spike.Shift

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

theorem next (h : Shadow.Regular a.r) (h3 : 3 ≤ q a.r i) :
    q a.r (i+2) = q a.r i-2 := by
  rw [← step h (i+1),← step h i,subtract (x := q a.r i) (by linarith),subtract (by linarith)]
  ring

def endAt (r : ℕ → ℝ) (i : ℕ) := r i < 3
def begins (r : ℕ → ℝ) (v : ℝ) (i : ℕ) := endAt r i ∧ r (i+2) < v

theorem exact_test (h : Precise a r) (ha : Controlled a C) :
    ∀ᶠ i in atTop, endAt r i ↔ endAt (q a.r) i := by
  filter_upwards [h.level ha (by decide : 0 < 3)] with i hi
  rw [Nat.cast_ofNat] at hi
  exact hi.elim (fun hh => iff_of_true hh.1 hh.2)
    fun hh => iff_of_false hh.1.not_gt hh.2.not_gt

def lift (a : Train) (r : ℕ → ℝ) (i : ℕ) :=
  if q a.r i < 3 then q a.r i else r (i+2)+2

theorem lifted (h : Precise a r) (ha : Controlled a C) : Faithful a (lift a r) := by
  apply faithful
  have ht := (h.accurate.limit.comp (tendsto_add_atTop_nat 2)).abs
  rw [abs_zero] at ht
  apply squeeze_zero_norm _ ht
  intro i
  rw [Real.norm_eq_abs,Function.comp_apply,lift]
  split
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  rename_i hi
  rw [next ha.late.regular (not_lt.mp hi)]
  exact le_of_eq (congrArg abs (by ring))

theorem repeated (law : Law a N) (h : Precise a r) (ha : Controlled a C)
    (b c : Bool) (hv : 1 ≤ v) :
    frequencyAt N b c (fun i => r (i+2) < v ∧ ¬endAt (q a.r) i) (half (v+2)-half 3) := by
  have hu : 3 ≤ v+2 := by linarith
  have hl := law.read b c (by linarith : 1 ≤ v+2)
    ((lifted h ha).strict (by linarith : 1 ≤ v+2))
  have hd := law b c 3 (by norm_num)
  refine congr (hl.diff hd ?_) (.of_forall fun i => ?_)
  · intro i hi
    rw [lift,if_pos hi]
    exact hi.trans_le hu
  unfold lift endAt
  split <;> simp_all only [not_true_eq_false,and_false,add_lt_add_iff_right]

def entrance (v : ℝ) := half v-(half (v+2)-half 3)

theorem starts (law : Law a N) (h : Precise a r) (ha : Controlled a C)
    (b c : Bool) (hv : 1 ≤ v) :
    frequencyAt N b c (begins r v) (entrance v) := by
  have ht := shift (law.read b c hv (h.accurate.faithful.strict hv))
  have hr := repeated law h ha b c hv
  refine congr (ht.diff hr (fun _ h => h.1)) ?_
  filter_upwards [exact_test h ha] with i hi
  unfold begins
  tauto

end
end Tidal.Spike
