import Tidal.WordEnergy.Flat
import Tidal.Landing.Entrance

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}


theorem paired_shift (h : Paired x y) (i : ℕ) : Paired (tail x i) y := by
  refine ⟨fun a b => ?_,fun a b => ?_,fun a b => ?_⟩
  · simpa only [tail,Function.iterate_add_apply] using h.1 (a+i) b
  · simpa only [tail,Function.iterate_add_apply] using h.2.1 (a+i) b
  · simpa only [tail,Function.iterate_add_apply] using h.2.2 (a+i) b

theorem target (hx : Point x) (h : Paired x y) (hz : z ∈ Icc (0:ℝ) 1)
    (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ k ≥ n, digit x k = n+1 ∧ dist (tail x (k+1)) z < ε := by
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp
    (show z ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one]; exact hz) ε he
  rw [dist_comm] at hw'
  let d := ((n+1:ℕ):ℝ)
  have hn : 1 ≤ d := by unfold d; push_cast; simp
  have hd : 1 < d+w := by linarith only [hw.1,hn]
  let r := 1/(d+w)
  have hr : 0 < r := one_div_pos.mpr (zero_lt_one.trans hd)
  obtain ⟨k,hk,ht⟩ := Landing.sample h hr ((div_lt_iff₀ (zero_lt_one.trans hd)).mpr (by rwa [one_mul]))
  have hu : Tendsto (fun l => 1/gaussMap^[k l] x - d) atTop (𝓝 w) := by
    have hh := (tendsto_const_nhds (x := (1:ℝ)) |>.div ht hr.ne').sub_const d
    simpa only [r,Pi.div_apply,one_div,inv_inv,add_sub_cancel_left] using hh
  obtain ⟨l,hl,ha,hb⟩ := ((hk.eventually (eventually_ge_atTop n)).and
    (hu.eventually (Filter.eventually_mem_set.mpr (inter_mem (isOpen_Ioo.mem_nhds hw)
      (isOpen_ball.mem_nhds (mem_ball.mpr hw')))))).exists
  have heq : digit x (k l) = n+1 := by
    obtain ⟨h₁,h₂⟩ := ha
    apply Nat.floor_eq_iff (by linarith only [hn,h₁] : 0 ≤ 1/gaussMap^[k l] x) |>.mpr
    change d ≤ _ ∧ _ < d+1
    constructor <;> linarith only [h₁,h₂]
  refine ⟨k l,hl,heq,?_⟩
  rw [hx.reciprocal,heq,show ((n+1:ℕ):ℝ) = d from rfl,add_sub_cancel_left] at hb
  exact mem_ball.mp hb

theorem complete (hx : Point x) (h : Paired x y) (ht : t ∈ Icc (0:ℝ) (log 2)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (residual x ∘ k) atTop (𝓝 t) := by
  have hc : Continuous (fun z : ℝ => log (1+z^2)) := by
    exact continuous_iff_continuousAt.mpr fun z =>
      (continuousAt_const.add (continuousAt_id.pow 2)).log (by simp; positivity)
  obtain ⟨z,hz,rfl⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hc.continuousOn
    (show t ∈ Icc (log (1+(0:ℝ)^2)) (log (1+(1:ℝ)^2)) by norm_num; exact ht)
  choose k hk hd he using fun n : ℕ =>
    target hx h hz n (by positivity : (0:ℝ) < 1/(n+1:ℝ))
  let a := fun n => k n+1
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun n => (hk n).trans (Nat.le_succ _)) tendsto_id
  obtain ⟨φ,hφ,hs⟩ := strictMono_subseq_of_tendsto_atTop ha
  have hp : Tendsto (fun n => tail x (a n)) atTop (𝓝 z) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (he n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hq : Tendsto (fun n => log (adjustment x (a n))) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    rw [mul_zero] at hzero
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hzero
    simpa [a,Real.dist_eq,hd] using flatten hx (k n)
  refine ⟨a ∘ φ,hs,?_⟩
  have hh := ((hc.tendsto z |>.comp hp).sub hq).comp hφ.tendsto_atTop
  rw [sub_zero] at hh
  exact hh

end
end Tidal.WordEnergy
