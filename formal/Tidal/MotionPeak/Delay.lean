import Tidal.MotionPeak.Location
import Tidal.MotionPeak.Accuracy

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β η r l : ℝ}

theorem bounded_delay (C : ℝ) (hb : 0 < β) (hb' : β < 1) :
    ∃ A : ℝ, ∀ a : Train, ∀ i, A ≤ a.T (i-1) →
      ∀ t, Window a i t C → allowance C (a.o.T t) ≤ exp (-(β*a.T i)) := by
  let η := (1+β)/2
  have hη : 0 < η := by unfold η; positivity
  have hh : β < η := by unfold η; linarith
  obtain ⟨A,hA⟩ := eventually_atTop.mp (bound C (show η < 1 by unfold η; linarith))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Selection.log_dominated 5 (128*C*η/(η-β)))
  refine ⟨max A B,fun a i hi t ht => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hi
  apply (hA _ (ha.trans (tile (arc_slot ht.arc)).2.1)).trans
  have hu := hB _ (hb.trans (a.time_mono.monotone (Nat.sub_le _ _)))
  rw [div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hh)] at hu
  apply exp_le_exp.mpr
  linarith only [hu,mul_le_mul_of_nonneg_left (abs_le.mp ht.area).1 hη.le]

theorem shrink (hd : 0 < δ) (hb : β < 1) :
    ∃ η, 0 < η ∧ η < 1 ∧ ∀ᶠ x in atTop,
      exp (-(η*x)) ≤ 1/2 ∧ exp (-(η*x)) ≤ δ/2 ∧
      2*x^2*(2*exp (-(η*x))+exp (-(η*x))/(δ/2)) ≤ exp (-(β*x)) := by
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt zero_lt_one hb)
  obtain ⟨h0,hb⟩ := max_lt_iff.mp hy
  have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h0))
  refine ⟨y,h0,hy',?_⟩
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    ht.eventually_le_const (half_pos hd),
    dominates (sub_pos.mpr hb) 2 (2*(2+1/(δ/2)))] with x hx ha he
  refine ⟨hx,ha,?_⟩
  have h := mul_le_mul_of_nonneg_right he.le (exp_pos (-(y*x))).le
  rw [← exp_add,show (y-β)*x + -(y*x) = -(β*x) by ring] at h
  exact (by ring : 2*x^2*(2*exp (-(y*x))+exp (-(y*x))/(δ/2)) =
    2*(2+1/(δ/2))*x^2*exp (-(y*x))).le.trans h

theorem margin (hd : δ ≤ |sin θ|) (he : |θ-l| ≤ δ/2) (z : ℝ) (hz : z ∈ uIcc θ l) :
    δ/2 ≤ |sin z| := by
  have hx : |θ-z| ≤ |θ-l| := by
    rcases mem_uIcc.mp hz with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
      linarith only [h.2]
    rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
    linarith only [h.1]
  exact le_trans (by linarith only [hd] : δ/2 ≤ |sin θ|-δ/2)
    (sub_le_comm.mp ((abs_sub_abs_le_abs_sub ..).trans ((abs_sin_sub_sin_le θ z).trans
      (hx.trans he))))

end
end Tidal.MotionPeak
