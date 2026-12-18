import Tidal.Grid.Boundary
import Tidal.Grid.Radix
import Tidal.Resolution.Edge

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation
open scoped ENNReal Classical

open Resolution (count count_gt)

def width (a : ℕ) := 1/(count a)^5

def steady (R a : ℕ) (U r : ℝ) : Set ℝ :=
  (gaussMap^[a] ⁻¹' Grid.edge (2*(R:ℝ)^Grid.places R U) r)ᶜ

variable {R a : ℕ} {U r x y Z : ℝ}

theorem steady_meas (R a : ℕ) (U r : ℝ) : MeasurableSet (steady R a U r) := by
  apply MeasurableSet.compl
  apply (measurable_gaussMap.iterate a)
  simp only [Grid.edge,ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem unchanged (hR : 1 < R) (hx : x ∈ steady R a U r) (hz : Z ≤ U)
    (hy : |gaussMap^[a] x-y| ≤ r) (j : ℕ) (hj : j ≤ Grid.places R Z) :
    Grid.display R j y = Grid.display R j (gaussMap^[a] x) := by
  have hl : 0 < log R := log_pos (by exact_mod_cast hR)
  exact (Grid.fixed hR (hj.trans (Nat.ceil_mono (div_le_div_of_nonneg_right hz hl.le)))
    hx hy).symm

private theorem cost (hR : 1 < R) (a : ℕ) (hu : 0 ≤ U) (hr : r ∈ Icc (0:ℝ) 1) :
    gaussMeasure (steady R a U r)ᶜ ≤ ENNReal.ofReal ((32*(R:ℝ)+8)*(exp U*r)) := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hR
  let A := 2*(R:ℝ)^Grid.places R U
  have ha : 0 < A := by unfold A; positivity
  rw [steady,compl_compl]
  refine (Grid.boundary ha hr.1 a).trans (ENNReal.ofReal_le_ofReal ?_)
  have hm : A ≤ 2*(R:ℝ)*exp U := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Grid.bounded hR hu) zero_le_two
  have he : 1+r ≤ 2 := by linarith only [hr.2]
  have ht : 2*A*(1+r)+2 ≤ (8*(R:ℝ)+2)*exp U := by
    have hg : 2*A*(1+r) ≤ 2*(2*(R:ℝ)*exp U)*2 := by
      have := hr.1
      gcongr
    linarith only [hg,one_le_exp_iff.mpr hu]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (mul_nonneg zero_le_two hr.1)) zero_le_two).trans_eq ?_
  ring

theorem avoid (hR : 1 < R) (U r : ℕ → ℝ) (hu : ∀ a, 0 ≤ U a)
    (hr : ∀ a, r a ∈ Icc (0:ℝ) 1) (hs : Summable fun a => exp (U a)*r a) :
    ∀ᵐ x ∂phase, ∀ᶠ a in atTop, x ∈ steady R a (U a) (r a) := by
  apply volume_restrict_absolutelyContinuous_gaussMeasure.ae_le
  filter_upwards [bc (E := fun a => (steady R a (U a) (r a))ᶜ)
    (hs.mul_left (32*(R:ℝ)+8)) (.of_forall fun a => cost hR a (hu a) (hr a))] with x hx
  exact hx.mono fun _ he => not_not.mp he

theorem off_grid (hR : 1 < R) :
    ∀ᵐ x ∂phase, ∀ᶠ a in atTop, x ∈ steady R a (3*log (count a)) (width a) := by
  apply avoid hR _ _ (fun a => mul_nonneg (by norm_num) (log_pos (count_gt a)).le)
  · intro a
    have h₀ := zero_lt_one.trans (count_gt a)
    exact ⟨by unfold width; positivity,one_div_le_one_div_of_le one_pos
      (one_le_pow₀ (count_gt a).le) |>.trans (by norm_num)⟩
  have hs : Summable (fun a : ℕ => 1/(count a)^2) :=
    (summable_nat_add_iff 4 (f := fun i => 1/(i:ℝ)^2)).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine hs.congr fun a => ?_
  have h₀ := zero_lt_one.trans (count_gt a)
  rw [show 3*log (count a) = log (count a^3) by rw [log_pow,Nat.cast_ofNat],
    exp_log (by positivity),width]
  field_simp

theorem fine_grid (hR : 1 < R) :
    ∀ᵐ x ∂phase, ∀ᶠ a in atTop, x ∈ steady R a (2*a) (exp (-4*a)) := by
  apply avoid hR _ _ (fun a => by positivity)
  · exact fun a => ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg a))⟩
  refine (summable_geometric_of_lt_one (exp_pos (-2)).le
    (exp_lt_one_iff.mpr (by norm_num))).congr fun a => ?_
  rw [← exp_nat_mul,← exp_add]
  congr 1
  ring

end
end Tidal.Bell
