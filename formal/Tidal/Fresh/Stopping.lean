import Tidal.Scale.Stopped

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

variable {x y z L ε r : ℝ} {n : ℕ}

/-- The different first digit fixes a stopping time. Two more digits
keep each whole stopped cylinder within a constant times the step. -/
abbrev Stops (x L r : ℝ) :=
  {w : Σ n, GaussWords (n+3) // ∃ y ε, Near L x y ε ∧ ε < r ∧
    splitAt x y = w.1 ∧ word y (w.1+3) = w.2}

def cell (w : Stops x L r) := gaussCylinder w.val.2.val

theorem split_of (h : Near L x y ε) (hz : Point z) (he : splitAt x y = n)
    (ha : Agree (n+3) y z) : splitAt x z = n := by
  apply (Scale.stopped_cell h he (z := z) ?_).1
  unfold cyl
  rw [same_word.mp ha]
  exact hz.mem _

theorem at_stop (w : Stops x L r) (hm : z ∈ cell w) :
    splitAt x z = w.val.1 ∧ |x-z| ≤ 5/3*L*r := by
  obtain ⟨y,ε,hy,hr,he,hp⟩ := w.property
  have hz : z ∈ cyl y (w.val.1+3) := by unfold cyl; rw [hp]; exact hm
  obtain ⟨h₁,h₂⟩ := Scale.stopped_cell hy he hz
  have hr' := mul_le_mul_of_nonneg_left hr.le (zero_le_one.trans hy.bound)
  exact ⟨h₁,by linarith only [h₂,hy.upper,hr']⟩

theorem marked (w : Stops x L r) (hz : Point z) (hm : z ∈ cell w) :
    w.val = ⟨splitAt x z,word z (splitAt x z+3)⟩ ∧ |x-z| ≤ 5/3*L*r := by
  have hw := hz.eq_word (w := w.val.2) hm
  obtain ⟨hd,hi⟩ := at_stop w hm
  exact ⟨by rw [hd,hw],hi⟩

theorem separate (x L r : ℝ) :
    Pairwise (fun a b : Stops x L r => Disjoint (cell a) (cell b)) := by
  rintro ⟨⟨n,u⟩,ha⟩ ⟨⟨k,v⟩,hb⟩ h
  apply disjoint_left.mpr
  intro z hu hv
  have he : n = k := (at_stop _ hu).1.symm.trans (at_stop _ hv).1
  subst k
  exact disjoint_left.mp (gaussWords_disjoint _ (show u ≠ v by rintro rfl; exact h rfl)) hu hv

theorem disjoint (x L r : ℝ) :
    Pairwise (fun a b : Stops x L r => AEDisjoint phase (cell a) (cell b)) :=
  fun _ _ h => (separate x L r h).aedisjoint

theorem packing (x L r : ℝ) :
    ∑' w : Stops x L r, phase (cell w) ≤ ENNReal.ofReal ((10/3)*L*r) := by
  rw [← measure_iUnion₀ (disjoint x L r) (fun w =>
    (measurableSet_gaussCylinder w.val.2.val).nullMeasurableSet)]
  let I := Icc (x-5/3*L*r) (x+5/3*L*r)
  have hi : (⋃ w : Stops x L r, cell w) ≤ᵐ[phase] I := by
    filter_upwards [point_ae] with z hz h
    obtain ⟨w,hw⟩ := mem_iUnion.mp h
    obtain ⟨hu,hv⟩ := abs_le.mp (marked w hz hw).2
    exact ⟨by linarith,by linarith⟩
  refine ((measure_mono_ae hi).trans (Measure.restrict_apply_le ..)).trans_eq ?_
  unfold I
  rw [Real.volume_Icc]
  congr 1
  ring

variable {V : ℕ → Set ℝ} {δ : ℝ}

def sweep (x L r : ℝ) (V : ℕ → Set ℝ) :=
  ⋃ w : Stops x L r, cell w ∩ (gaussMap^[w.val.1+3] ⁻¹' V w.val.1)

theorem measurable_sweep (x L r : ℝ) (hv : ∀ n, MeasurableSet (V n)) :
    MeasurableSet (sweep x L r V) :=
  MeasurableSet.iUnion fun w => (measurableSet_gaussCylinder w.val.2.val).inter
    ((measurable_gaussMap.iterate _) (hv _))

theorem cover (h : Near L x y ε) (hr : ε < r)
    (hv : gaussMap^[splitAt x y+3] y ∈ V (splitAt x y)) : y ∈ sweep x L r V := by
  let n := splitAt x y
  let w : Stops x L r := ⟨⟨n,word y (n+3)⟩,y,ε,h,hr,rfl,rfl⟩
  exact mem_iUnion.mpr ⟨w,h.right.mem _,hv⟩

theorem sweep_bound (hv : ∀ n, MeasurableSet (V n))
    (hc : ∀ w : Stops x L r, phase (V w.val.1) ≤ ENNReal.ofReal δ) :
    phase (sweep x L r V) ≤ 2*ENNReal.ofReal δ*ENNReal.ofReal ((10/3)*L*r) := by
  refine (measure_iUnion_le _).trans (le_trans ?_
    (mul_le_mul_right (packing x L r) (2*ENNReal.ofReal δ)))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  have h := on_cylinder w.val.2 (V w.val.1)
  rw [Measure.map_apply (measurable_gaussMap.iterate _) (hv _),
    Measure.restrict_apply' (measurableSet_gaussCylinder _),inter_comm,
    Measure.smul_apply,smul_eq_mul] at h
  refine (h.trans (mul_le_mul_right (hc w) _)).trans_eq ?_
  rw [mul_right_comm]
  rfl

theorem late (x : ℝ) (hL : 1 ≤ L) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : Stops x L r, N ≤ w.val.1 := by
  have ht := one_pos.trans_le hL
  have hq := Q_pos x (N+3)
  filter_upwards [(eventually_lt_nhds (show 0 < 1/(16*L*Q x (N+3)^2) by positivity)).filter_mono
    nhdsWithin_le_nhds] with r hr w
  obtain ⟨y,ε,hy,he,hp,_⟩ := w.property
  by_contra! hn
  have hv := hy.large hy.spec.2.1
  rw [hp] at hv
  have hu : 16*L*Q x (w.val.1+3)^2 ≤ 16*L*Q x (N+3)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Q_pos ..).le
      (Q_mono _ (Nat.add_le_add_right hn.le 3)) _) (by positivity)
  have hε := (lt_div_iff₀ (by positivity)).mp (he.trans hr)
  linarith only [hv,hε,mul_le_mul_of_nonneg_right hu hy.pos.le]

end
end Tidal.Fresh
