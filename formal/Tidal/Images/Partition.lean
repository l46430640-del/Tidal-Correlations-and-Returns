import Tidal.Images.Histogram

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

theorem partition (h : Histogram A r) (hu : 1 ≤ u) (hv : u < v) (hB : Bin u v B)
    (hf : ContinuousOn f (Icc u v)) (hε : 0 < ε) (hg : Near r g f B ε) :
    Good A r g f ε u v B := by
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((v-u)/δ)
  suffices ∀ (n : ℕ) (x y : ℝ) (D : Set ℝ), u ≤ x → x < y → y ≤ v → D ⊆ B →
      Bin x y D → y-x < ((n:ℝ)+1)*δ → Good A r g f ε x y D by
    exact this n u v B le_rfl hv le_rfl Subset.rfl hB
      (by linarith only [(div_lt_iff₀ hδ).mp hn,hδ])
  intro k
  induction k with
  | zero =>
    intro x y D hx hy hz hd hb hw
    have hi := Icc_subset_Icc hx hz
    refine close h (hu.trans hx) hy hb (hf.mono hi) hε (hg.mono fun _ hh _h => hh (hd _h))
      (c := f x) ?_
    intro t ht
    apply le_of_lt
    rw [← Real.dist_eq]
    apply hc t (hi ht) x (hi (left_mem_Icc.mpr hy.le))
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    push_cast at hw
    linarith only [ht.2,hw]
  | succ k ih =>
    intro x y D hx hy hz hd hb hw
    let w := (x+y)/2
    have hw₁ : x < w := by unfold w; linarith
    have hw₂ : w < y := by unfold w; linarith
    obtain ⟨hl,hh⟩ := split hb hw₁ hw₂
    push_cast at hw
    have hp : 0 ≤ (k:ℝ)*δ := by positivity
    refine adjacent ((zero_lt_one.trans_le hu).trans_le hx) hw₁.le hw₂.le
      (hf.mono (Icc_subset_Icc hx hz)) ?_ ?_
    · exact ih x w _ hx hw₁ (hw₂.le.trans hz) (inter_subset_left.trans hd) hl
        (by unfold w; linarith only [hp,hw])
    exact ih w y _ (hx.trans hw₁.le) hw₂ hz (inter_subset_left.trans hd) hh
      (by unfold w; linarith only [hp,hw])

end
end Tidal.Images
