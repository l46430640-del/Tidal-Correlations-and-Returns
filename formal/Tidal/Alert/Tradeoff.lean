import Tidal.Alert.Lead

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover
open Watch (time Regular)

variable {ι : Type*} {l : Filter ι} {x K : ℝ} {S : Set ℝ} {m M : ι → ℝ}
  {a n : ι → ℕ}

/-- If precision dominates the logarithmic uncertainty, the number
of marks still to come is M/h even for M = o(m). A prefix
limit alone would not give the slope in this regime. -/
theorem Lead.rate (hr : Regular S) (hx : x ∈ S) (hK : 1 ≤ K)
    (ht : Tendsto M l atTop) (he : Tendsto (fun i => log (m i)/M i) l (𝓝 0))
    (hl : ∀ᶠ i in l, Lead x (m i) (M i) K (n i) (a i)) :
    Tendsto (fun i => (n i-a i:ℝ)/M i) l (𝓝 (1/h)) := by
  let j := fun i => n i-a i
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hj : Tendsto (fun i => (j i:ℝ)) l atTop := by
    apply tendsto_atTop_mono' l _ (ht.atTop_div_const (by positivity : 0 < 2*K))
    filter_upwards [hl] with i hi
    rw [div_le_iff₀ (by positivity),mul_comm]
    simpa [j,Nat.cast_sub hi.early.le] using hi.order.1
  have hj' := hj.eventually (eventually_gt_atTop 0)
  have hw : Tendsto (fun i => log (m i)/j i) l (𝓝 0) := by
    have ht' := he.const_mul (2*K)
    rw [mul_zero] at ht'
    have hf : ∀ᶠ i in l, 0 ≤ log (m i) := hl.mono fun i hi =>
      by linarith only [log_size_pos (a i),hi.small]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' ?_ ?_
    · exact hf.mono fun _ hi => div_nonneg hi (Nat.cast_nonneg _)
    filter_upwards [hl,hf,hj',ht.eventually (eventually_gt_atTop 0)] with i hi hh ha hb
    have h₁ : M i ≤ 2*K*j i := by simpa [j,Nat.cast_sub hi.early.le] using hi.order.1
    rw [← mul_div_assoc,div_le_div_iff₀ ha hb]
    linarith only [mul_le_mul_of_nonneg_left h₁ hh]
  have hs : Tendsto (fun i => log (size (a i))/j i) l (𝓝 0) := by
    have hu := hw.const_mul 2
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (.of_forall fun i => div_nonneg (log_size_pos _).le (Nat.cast_nonneg _)) ?_
    exact hl.mono fun i hi => by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hi.small (Nat.cast_nonneg _)
  have hu := hr.asymptotic (Z := fun _ => x) (.of_forall fun _ => hx)
    (tendsto_natCast_atTop_iff.mp hj) hs
  have hv := (hw.const_mul (10*K)).add (hj.const_div_atTop (2*log 2))
  rw [mul_zero,zero_add] at hv
  have hq : Tendsto (fun i => M i / j i) l (𝓝 h) := by
    have h₁ := hu.sub hv
    have h₂ := hu.add hv
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    have hw' (i) (hi : Lead x (m i) (M i) K (n i) (a i)) :
        let v := sum (gaussMap^[a i] x) (j i)/j i
        let e := 10*K*(log (m i)/j i)+2*log 2/j i
        v-e ≤ M i/j i ∧ M i/j i ≤ v+e := by
      intro v e
      have hadd : sum x (a i+j i) = sum x (a i)+sum (gaussMap^[a i] x) (j i) :=
        birkhoffSum_add ..
      rw [show a i+j i = n i from Nat.add_sub_of_le hi.early.le] at hadd
      have ha := (hr.point _ hx).logQ (a i)
      have hn := (hr.point _ hx).logQ (n i)
      have hb := abs_le.mp hi.price
      unfold time at hb
      unfold v e
      rw [← mul_div_assoc,← add_div,← sub_div,← add_div]
      constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
        linarith only [ha.1,ha.2,hn.1,hn.2,hb.1,hb.2,hadd]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (hl.mono fun _ hi => (hw' _ hi).1) (hl.mono fun _ hi => (hw' _ hi).2)
  rw [one_div]
  refine (hq.inv₀ hpos.ne').congr' ?_
  filter_upwards [hl] with i hi
  simp only [inv_div,j,Nat.cast_sub hi.early.le]

end
end Tidal.Alert
