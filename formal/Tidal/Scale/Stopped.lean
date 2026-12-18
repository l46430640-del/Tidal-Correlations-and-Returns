import Tidal.Scale.Width

open Set Filter Topology Real
namespace Tidal.Scale
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped Classical

/-- The whole open cylinder, including rational points, has the same
first mismatch. This estimate does not require a chart of rates. -/
theorem stopped_cell {L x y ε z : ℝ} {n : ℕ}
    (h : Streak.Near L x y ε) (hn : Echo.splitAt x y = n) (hz : z ∈ cyl y (n+3)) :
    Echo.splitAt x z = n ∧ |x-z| ≤ 5/3*|x-y| := by
  obtain ⟨_,hd⟩ := h.spec
  rw [hn] at hd
  have ht (i : ℕ) (hi : i ≤ n) : digit z i = digit y i :=
    (Watch.cylinder_step h.right hz (by omega : i < n+3)).2.2.2
  constructor
  · apply first_eq (P := fun i => digit x i ≠ digit z i)
    exact ⟨by dsimp only; rw [ht n le_rfl]; exact hd.1,
      fun i hi => by dsimp only; rw [ht i hi.le]; exact hd.2 i hi⟩
  have hh : IsPreconnected (cyl y (n+3)) :=
    isPreconnected_Ioo.image (branch _ _)
      ((continuous_branch _ _ le_rfl).mono Ioo_subset_Icc_self)
  have hv := measure_mono (μ := MeasureTheory.volume)
    (hh.ordConnected.uIcc_subset hz (h.right.mem _))
  rw [Real.volume_interval,length,ENNReal.ofReal_le_ofReal_iff (len_pos _ _).le] at hv
  have hp := protected_sum h.left h.right hd.1
  linarith only [abs_sub_le x y z,hv,hp,len_pos x (n+3)]

theorem stopped {A σ l m r : ℝ} {E : Set ℝ} {f : ℝ → ℝ}
    (h : Calibrated A σ E f) (ha : error A ≤ 1/32)
    (hl : l ∈ E) (hm : m ∈ E) (hne : l ≠ m) (hr : |m-l| < r) :
    let n := Echo.splitAt (f l) (f m)
    ∀ z ∈ cyl (f m) (n+3), Echo.splitAt (f l) z = n ∧ |f l-z| ≤ 5/3*|f l-f m| ∧ |f l-z| < 7*r := by
  intro n z hz
  obtain ⟨hn,he⟩ := stopped_cell (h.separation hl hm hne).near rfl hz
  exact ⟨hn,he,by linarith only [(h.gap ha hl hm).2,he,hr,abs_nonneg (m-l)]⟩

end
end Tidal.Scale
