import Tidal.Science.Selected

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Frequency of eras with a selected negative cut, tested
directly on the sets of events of the observers. -/

theorem replace_together {f g f' g' : ℕ → Prop} {p : ℝ}
    (hf : ∀ᶠ i in atTop, f i ↔ f' i) (hg : ∀ᶠ i in atTop, g i ↔ g' i)
    (h : Tendsto (together f' g') atTop (𝓝 p)) :
    Tendsto (together f g) atTop (𝓝 p) := by
  obtain ⟨m,hm⟩ := (hf.and hg).exists_forall_of_atTop
  let cost (i : ℕ) := (if f i ∧ g i then (1:ℝ) else 0) - (if f' i ∧ g' i then (1:ℝ) else 0)
  have he {N : ℕ} (hN : m ≤ N) :
      (∑ i ∈ Finset.range N, cost i) = ∑ i ∈ Finset.range m, cost i := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Finset.sum_range_add,add_eq_left]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨ha,hb⟩ := hm (m+i) (Nat.le_add_right _ _)
    simp only [cost,if_congr (and_congr ha hb) rfl rfl,sub_self]
  have hd : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range m, cost i)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [← zero_add p]
  apply (hd.add h).congr'
  filter_upwards [eventually_ge_atTop m] with N hN
  rw [← he hN,together,together]
  unfold cost
  rw [Finset.sum_sub_distrib,sub_div,sub_add_cancel]

variable {A C x y : ℝ} (b : Logbook A C x) (c : Logbook A C y) (d : Logbook A C x)

theorem PairData.picked (p : PairData x y) :
    Tendsto (together b.picked d.picked) atTop (𝓝 Ranks.share) ∧
    Tendsto (together b.picked c.picked) atTop (𝓝 (Ranks.share^2)) :=
  ⟨replace_together b.pick d.pick (p.band b c d).1,replace_together b.pick c.pick (p.band b c d).2⟩

end
end Tidal.Letter
