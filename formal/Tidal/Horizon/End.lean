import Tidal.Reduced.Causal
import Tidal.Liouville.Tail

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Horizon
noncomputable section
open scoped NNReal

open Real
open scoped ContDiff ENat
variable {A B t x : ℝ} {f r c : ℝ → ℝ}

theorem convergence (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ s ≥ A, ∀ t ≥ s, |f t-f s| ≤ r s-r t) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ s ≥ A, |f s-L| ≤ r s := by
  have ht : Tendsto (fun u : ℝ => A+u) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b-A)).mono fun _ hb => by linarith
  have hu : Tendsto (fun u : ℝ => u-A) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b+A)).mono fun _ hb => by linarith
  obtain ⟨L,hL,he⟩ := Liouville.convergence (f := fun u => f (A+u)) (hr.comp ht)
    (fun s hs t ht => by rw [abs_sub_comm]; exact h _ (by linarith) _ (by linarith))
  refine ⟨L,?_,fun s hs => ?_⟩
  · simpa [Function.comp_def] using hL.comp hu
  simpa only [Function.comp_apply,add_sub_cancel] using he (s-A) (sub_nonneg.mpr hs)

theorem confined (hr : Remaining r c) (ht : A ≤ t)
    (hc : ContinuousOn f (Icc A t))
    (hd : ∀ s ∈ Icc A t, |f s-f A| ≤ r A →
      ∃ v, HasDerivAt f v s ∧ |v| ≤ c s) : |f t-f A| < r A := by
  let w (u : ℝ) := |f u-f A|
  have hw : ContinuousOn w (Icc A t) := (hc.sub continuousOn_const).abs
  have h₀ : w A < r A := by simpa [w] using hr.pos A
  have hi {s} (hs : s ∈ Icc A t) (hh : r A ≤ w s) :
      ∃ u ∈ Icc A s, w u = r A :=
    intermediate_value_Icc hs.1 (hw.mono (Icc_subset_Icc_right hs.2)) ⟨h₀.le,hh⟩
  by_contra! hh
  have hk : IsCompact {s | s ∈ Icc A t ∧ w s = r A} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hw continuousOn_const)
      (fun _ hp => hp.1)
  obtain ⟨u,⟨hu,he⟩,hl⟩ := hk.exists_isLeast (hi (right_mem_Icc.mpr ht) hh)
  apply (show r A-r u < r A from sub_lt_self _ (hr.pos u)).not_ge
  apply he.ge.trans
  apply Reduced.causal hr hu.1
  intro s hs
  have hs' := Icc_subset_Icc_right hu.2 hs
  apply hd s hs'
  change w s ≤ r A
  by_contra! hn
  obtain ⟨v,hv,hv'⟩ := hi hs' hn.le
  have ha := hl (show v ∈ _ from ⟨⟨hv.1,hv.2.trans hs'.2⟩,hv'⟩)
  rw [le_antisymm hs.2 (ha.trans hv.2)] at hn
  exact hn.ne' he

theorem destination (hr : Remaining r c)
    (hc : ∀ s ≥ A, ContinuousAt f s)
    (hd : ∀ s ≥ A, |f s-f A| ≤ r A → ∃ v, HasDerivAt f v s ∧ |v| ≤ c s) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧ ∀ s ≥ A, |f s-L| ≤ r s ∧ |f s-f A| < r A := by
  have hi (s) (hs : A ≤ s) := confined hr hs
    (fun u hu => (hc u hu.1).continuousWithinAt) (fun u hu => hd u hu.1)
  obtain ⟨L,hL,he⟩ := convergence hr.limit (f := f) (A := A) fun s hs _ ht =>
    Reduced.causal hr ht fun u hu =>
      hd u (hs.trans hu.1) (hi _ (hs.trans hu.1)).le
  exact ⟨L,hL,fun s hs => ⟨he s hs,hi s hs⟩⟩

end
end Tidal.Horizon
