import Tidal.Grid.Cells
import Tidal.Scale.Interval

open Set Filter Topology Real
namespace Tidal.Grid
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped ENNReal Classical

variable {u A x y : ℝ} {k : ℕ}

/-- At a large digit k steps later the whole possible error,
transported back to this round, is small on the scale of the cylinder. -/
def hazard (A u : ℝ) (k : ℕ) :=
  {x | gaussMap^[k] x < u ∧ x ∈ edge A (64*u^2/Q x k^2)}

theorem measurable (A u : ℝ) (k : ℕ) : MeasurableSet (hazard A u k) := by
  change MeasurableSet ({x | gaussMap^[k] x < u} ∩
    {x | ∃ j : ℤ, |x-j/A| ≤ 64*u^2/Q x k^2})
  simp only [ofPred_exists]
  exact (measurableSet_lt (measurable_gaussMap.iterate k) measurable_const).inter
    (MeasurableSet.iUnion fun _ => measurableSet_le
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) (measurable_const.div ((mQ k).pow_const 2)))

theorem decay (x : ℝ) (k : ℕ) : len x k ≤ (1/2:ℝ)^k := by
  have h := Scale.decay x 0 k
  rw [zero_add,show len x 0 = 1 by simp [len,gaussPrefixLength,gaussDenoms]] at h
  rw [div_pow,one_pow,le_div_iff₀ (by positivity),mul_comm]
  exact h

private theorem room (hx : Point x) (hy : Point y) (ha : Agree k x y)
    (h₁ : gaussMap^[k] x < u) (h₂ : gaussMap^[k] y < u) :
    |y-x| ≤ 2*u*len x k := by
  have he := (Watch.expansion_bounds hx hy ha).1
  rw [Watch.time,two_mul,exp_add,exp_log (Q_pos ..),← sq] at he
  have hv := he.trans (abs_le.mpr (show -u ≤ gaussMap^[k] x-gaussMap^[k] y ∧
      gaussMap^[k] x-gaussMap^[k] y ≤ u by
    constructor <;> linarith only [h₁,h₂,(hx.iter k).1.1,(hy.iter k).1.1]))
  have hp := Q_pos x k
  rw [abs_sub_comm]
  have ht := (le_div_iff₀ (sq_pos_of_pos hp)).mpr (by rwa [mul_comm] : |x-y| * Q x k^2 ≤ u)
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (len_bounds _ _).1
    (mul_nonneg two_pos.le ((hx.iter k).1.1.trans h₁).le)))
  exact le_of_eq (by field_simp)

def charge (A u : ℝ) (k : ℕ) := (260*A*u*(1/2:ℝ)^k+2)*(256*u^2)

private theorem local_bound (hA : 0 < A) (hu : 0 < u) (hv : u ≤ 1) (w : GaussWords k) :
    phase (hazard A u k ∩ gaussCylinder w.val) ≤
      ENNReal.ofReal (charge A u k)*phase (gaussCylinder w.val) := by
  by_cases he : ∃ x ∈ hazard A u k ∩ gaussCylinder w.val, Point x
  · obtain ⟨x,⟨hx,hw⟩,hp⟩ := he
    rw [← hp.eq_word hw]
    let L := len x k
    have hL : 0 < L := len_pos _ _
    have sub : (hazard A u k ∩ cyl x k : Set ℝ) ≤ᵐ[phase]
        (Resolution.near x (2*u*L) ∩ edge A (128*u^2*L) : Set ℝ) := by
      filter_upwards [point_ae] with y hy
      rintro ⟨⟨h₁,j,hj⟩,h₂⟩
      have ha : Agree k x y := same_word.mpr (hy.eq_word h₂).symm
      obtain ⟨hl,hr⟩ := abs_le.mp (room hp hy ha hx.1 h₁)
      refine ⟨⟨by linarith,by linarith⟩,j,hj.trans ?_⟩
      rw [← same_Q ha]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (len_bounds x k).1 (by positivity))
      have := Q_pos x k
      exact le_of_eq (by field_simp; ring)
    change phase (hazard A u k ∩ cyl x k) ≤ _ * phase (cyl x k)
    refine (measure_mono_ae sub).trans ((Measure.restrict_apply_le ..).trans
      ((fringe hA (by positivity) (by positivity) x).trans ?_))
    rw [Trim.phase_length,← ENNReal.ofReal_mul (by unfold charge; positivity)]
    apply ENNReal.ofReal_le_ofReal
    change _ ≤ charge A u k*L
    rw [charge,mul_assoc _ (256*u^2),show 2*(128*u^2*L) = 256*u^2*L by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hl : 2*u*L+128*u^2*L ≤ 130*u*(1/2:ℝ)^k := by
      have ht : L ≤ (1/2:ℝ)^k := decay x k
      linarith only [mul_le_mul_of_nonneg_left ht hu.le,
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hu.le hv (by decide : 2 ≠ 0)) hL.le]
    linarith only [mul_le_mul_of_nonneg_left hl hA.le]
  apply le_trans _ (zero_le (a := ENNReal.ofReal (charge A u k)*phase (gaussCylinder w.val)))
  refine le_trans (measure_mono_ae (t := (∅ : Set ℝ)) ?_) (measure_empty.le)
  filter_upwards [point_ae] with x hx h
  exact (he ⟨x,h,hx⟩).elim

theorem cost (hA : 0 < A) (hu : 0 < u) (hv : u ≤ 1) (k : ℕ) :
    phase (hazard A u k) ≤ ENNReal.ofReal (charge A u k) := by
  have sub : hazard A u k ≤ᵐ[phase]
      ⋃ w : GaussWords k, hazard A u k ∩ gaussCylinder w.val := by
    filter_upwards [point_ae] with x hx h
    exact mem_iUnion.mpr ⟨word x k,h,hx.mem k⟩
  refine (measure_mono_ae sub).trans ((measure_iUnion_le _).trans
    ((ENNReal.tsum_le_tsum (local_bound hA hu hv)).trans ?_))
  rw [ENNReal.tsum_mul_left,← measure_iUnion (gaussWords_disjoint k)
    (fun _ => measurableSet_gaussCylinder _)]
  exact (mul_le_mul_right (measure_mono (subset_univ _)) _).trans_eq
    (by rw [measure_univ,mul_one])

end
end Tidal.Grid
