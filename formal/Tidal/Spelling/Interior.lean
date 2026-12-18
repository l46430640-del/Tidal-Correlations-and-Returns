import Tidal.Spelling.Product

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

variable {T : Set ℝ} {v : ℝ}

/-- A common margin can retain any prescribed amount less than the
mass of the target. A finite-word label may be fixed on each ball. -/
theorem portions {ι : Type} (F : ι → Set ℝ) (hv : 0 < v) (hT : v < phase.real T)
    (h : ∀ x ∈ T, Base x → ∃ r > (0:ℝ), ∃ i, ∀ y, Point y → |x-y| ≤ r → y ∈ F i) :
    ∃ r > (0:ℝ), ∃ A : Set ℝ, MeasurableSet A ∧ v ≤ phase.real A ∧
      ∀ x ∈ A, ∃ i, ∀ y, Point y → |x-y| ≤ r → y ∈ F i := by
  let u (n : ℕ) := 1/((n:ℝ)+1)
  let I n := {x | ∃ i, ∀ y, Point y → |x-y| ≤ u n → y ∈ F i}
  let J n := interior (I n)
  have hm : Monotone J := by
    intro i j hij
    refine interior_mono ?_
    rintro x ⟨k,hk⟩
    exact ⟨k,fun y hy ht => hk y hy (ht.trans
      (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩
  have he : phase.real T ≤ phase.real (⋃ n, J n) := by
    apply mono
    filter_upwards [base_ae] with x hx ht
    obtain ⟨r,hr,k,hh⟩ := h x ht hx
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hr).exists
    refine mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Metric.mem_nhds_iff.mpr ⟨r-u n,sub_pos.mpr hn,?_⟩
    intro y hy
    refine ⟨k,?_⟩
    intro z hz ht
    rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at hy
    exact hh z hz (by linarith only [abs_sub_le x y z,hy,ht])
  have hu : ENNReal.ofReal v < phase (⋃ n, J n) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_lt_ofReal_iff (hv.trans (hT.trans_le he)) |>.mpr (hT.trans_le he)
  rw [hm.measure_iUnion] at hu
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hu
  refine ⟨u n,by unfold u; positivity,J n,isOpen_interior.measurableSet,?_,
    fun _ hx => (show _ ∈ I n from interior_subset hx)⟩
  have hl := ENNReal.toReal_mono (measure_ne_top _ _) hn.le
  rwa [ENNReal.toReal_ofReal hv.le] at hl

/-- Keep a uniform margin about all but at most half the targets.
Only the actual nearby phases need to pass the test. -/
theorem robust (hv : 0 < v) (hT : v ≤ phase.real T)
    (h : ∀ x ∈ T, Base x → ∃ r > (0:ℝ), ∀ y, Point y → |x-y| ≤ r → y ∈ T) :
    ∃ r > (0:ℝ), ∃ A : Set ℝ, MeasurableSet A ∧ v/2 ≤ phase.real A ∧
      ∀ x ∈ A, ∀ y, Point y → |x-y| ≤ r → y ∈ T := by
  obtain ⟨r,hr,A,ha,hv,hh⟩ := portions (fun _ : Unit => T) (half_pos hv)
    ((half_lt_self hv).trans_le hT) (by
      intro x hx hb
      obtain ⟨r,hr,hh⟩ := h x hx hb
      exact ⟨r,hr,(),hh⟩)
  exact ⟨r,hr,A,ha,hv,fun x hx => (hh x hx).choose_spec⟩

end
end Tidal.Spelling
