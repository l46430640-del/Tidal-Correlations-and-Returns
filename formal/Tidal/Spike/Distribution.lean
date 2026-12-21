import Tidal.Spike.Length

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Spike
noncomputable section
open scoped NNReal

open Real Shadow Pulse Polarity Latitude
open scoped Classical
variable {a : Train} {r : ℕ → ℝ} {N : ℝ → ℕ} {C u v d : ℝ}
  {b c : Bool} {n i k : ℕ} {P Q : ℕ → Prop}

theorem finish_rate (law : Law a N) (h : Precise a r) (b c : Bool) :
    frequencyAt N b c (endAt r) (half 3) :=
  law.read b c (by norm_num : (1:ℝ) ≤ 3) (h.accurate.faithful.strict (by norm_num))

theorem length_rate (law : Law a N) (h : Precise a r) (ha : Controlled a C)
    (b c : Bool) (n : ℕ) :
    frequencyAt N b c (length r n) (entrance (edge (n+1))-entrance (edge n)) := by
  have he : Precise a (q a.r) := fun _ _ => .of_forall fun _ => by
    rw [sub_self,abs_zero]
    exact (exp_pos _).le
  have hf := fun k => starts law he ha b c (edge_low k)
  refine congr ((hf (n+1)).diff (hf n) ?_) ?_
  · intro i hi
    exact ⟨hi.1,hi.2.trans (by rw [edge_next]; linarith)⟩
  filter_upwards [transport (exact_test h ha)] with i hi
  rw [hi,length_bin ha.late.regular]

theorem last_rate (law : Law a N) (h : Precise a r)
    (b c : Bool) (hu : 1 ≤ u) (hv : u ≤ 3) :
    frequencyAt N b c (fun i => endAt r i ∧ r i < u) (half u) :=
  congr (law.read b c hu (h.accurate.faithful.strict hu))
    (.of_forall fun _ => (and_iff_right_of_imp fun hh => hh.trans_le hv).symm)

theorem positive : 0 < half 3 := by
  have := Real.log_pos (by norm_num : (1:ℝ)<3)
  unfold half
  positivity

theorem normalized (hv : 1 ≤ v) :
    entrance v / half 3 = log (3*v/(v+2))/log 3 := by
  have hp := zero_lt_one.trans_le hv
  have := Real.log_pos (by norm_num : (1:ℝ)<3)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hp.ne']
  unfold entrance half
  field_simp
  ring

def probability (n : ℕ) := log (((2:ℝ)*n+1)^2/((2*n-1)*(2*n+3)))/log 3

theorem weight (n : ℕ) :
    (entrance (edge (n+1))-entrance (edge n)) / half 3 = probability (n+1) := by
  let x := edge n
  have hp : 0 < x := zero_lt_one.trans_le (edge_low n)
  have hr : probability (n+1) = log ((x+2)^2/(x*(x+2+2)))/log 3 := by
    unfold probability x edge
    push_cast
    ring_nf
  rw [hr,sub_div,normalized (edge_low _),normalized (edge_low _),edge_next]
  change log (3*(x+2)/(x+2+2))/log 3 - log (3*x/(x+2))/log 3 = _
  rw [← sub_div,← log_div (by positivity) (by positivity)]
  congr 2
  field_simp

end
end Tidal.Spike
