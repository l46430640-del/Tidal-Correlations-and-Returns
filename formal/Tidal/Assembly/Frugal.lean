import Tidal.Assembly.Marginal

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Crossover
open Budget (stride levy)
open Spelling (shared peak)
open Cluster (budget)
open scoped ENNReal

variable {δ d C σ B η : ℝ} {u : Flux.Base} {S U : Set ℝ}
  {N : Assembly δ d C σ u S} {l : S}

def ones (N : Assembly δ d C σ u S) (l : S) (ε : ℝ) :=
  shared (Selection.record u l) (Selection.record u (N.rate l ε))

theorem Precision.tail (h : N.Precision) (hm : MeasurableSet S) (l : S) {r : ℝ}
    (hr : 0 < r) (k : ℕ) :
    volume (Ioo 0 r ∩ {ε | ε ∈ N.changes l ∧ k ≤ N.ones l ε}) ≤
      ENNReal.ofReal (19/2*peak k*r) := by
  refine (measure_mono ?_).trans
    (Spelling.tail h.chart h.small hm (Selection.measurable_record u) l.2 hr k)
  rintro ε ⟨hi,he,hk⟩
  refine ⟨hi,?_,?_⟩
  · rw [← N.rate_mem he]
    exact (N.rate l ε).2
  rw [← N.rate_mem he]
  exact hk

/-- With fixed lag allowance L, only the matched ones cost a growing
amount. The additive constant is independent of L. -/
theorem frugal (hU : U ⊆ N.changes l) (h : Budget.Piece (Selection.record u l)
    (fun ε => Selection.record u (l.val+ε)) U) (B : ℝ) (hη : 0 < η)
    (L w k : ℕ) (hw : 0 < w) (b : ℝ) :
    ∀ᶠ ε in 𝓝[U] 0, (N.positions l ε).1 ≤ (N.positions l ε).2+L → N.ones l ε < k →
      N.Advance l B η ε (budget (2*(w:ℝ)+2*k+22) b ε) 1 w := by
  let W := w+k+3
  have hw' : 1 ≤ W := by unfold W; omega
  have hv : 1 ≤ (W:ℝ) := by exact_mod_cast hw'
  have hm := m_top.mono_left (nhdsWithin_mono 0
    (hU.trans (N.model 0 l).selection.law.positive))
  filter_upwards [h.guarded hU (N.model 0 l) B hη,
    hm.eventually (Budget.fixed_cost hw' b),
    hm.eventually ((Budget.levy_top (zero_lt_one.trans_le hv)).eventually
      (eventually_ge_atTop (log 96*L)))] with ε he hW hL hg hk
  have hl := zero_lt_one.trans_le (hv.trans hW.1)
  have ht : stride (1/log (m ε)) (m ε) = 1 := by rw [stride,one_div_mul_cancel hl.ne',Nat.ceil_one]
  let M := budget (2*(w:ℝ)+2*k+22) b ε
  have hp := div_mul_cancel₀ M hl.ne'
  rw [show 2*(W:ℝ)+16 = 2*(w:ℝ)+2*k+22 by unfold W; push_cast; ring] at hW
  refine ⟨by simpa only [Nat.cast_one] using ht,hp,?_⟩
  simp only [Nat.cast_one]
  refine he _ (one_div_pos.mpr hl) w W (ht.le.trans hw) ⟨hv,hW.1⟩
    (by unfold W; omega) ?_ _ (hW.2.1.trans_eq hp.symm) (hp.trans_le hW.2.2)
  intro a ha hu
  rw [ht] at hu
  exact Budget.shared_bill (w := w) (k := k) (Budget.levy_pos ..) ha
    (Nat.le_of_lt_succ hu) hg hL hk

end
end Tidal.Letter.Assembly
