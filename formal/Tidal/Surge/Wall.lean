import Tidal.Surge.Sweep
import Tidal.Taub.Label

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Surge
noncomputable section
open scoped NNReal

open Real Turn Shadow
variable {o : Orbit} {t u v x y d K b : ℝ} {a : Train} {i j : ℕ}
open Pulse

theorem wall_bounds (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ width a i) :
    |a.o.j t| ≤ a.o.R t*cosh (a.o.s t) ∧
    a.o.R t*cosh (a.o.s t) ≤ √(a.o.e t)*small a i := by
  have hr := a.o.rpos (active ht)
  have he := positive (active ht)
  have hq : 0 < small a i := exp_pos _
  have hb := (depth_lower ht).trans (a.o.amp_le
    ((a.starts (i-1)).trans (le_min ((zeroes a).monotone (Nat.sub_le ..)) (arc_slot ht).1))
      (min_le_right _ _))
  rw [Orbit.amp,le_div_iff₀ (sq_pos_of_pos hr)] at hb
  have ho := bounded hs
  constructor
  · rw [Orbit.j,abs_mul,abs_of_pos hr]
    apply mul_le_mul_of_nonneg_left _ hr.le
    exact le_of_sq_le_sq (by rw [sq_abs]; exact ho.1) (cosh_pos _).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt he.le,mul_comm (a.o.R t^2)]
  exact (mul_le_mul_of_nonneg_right ho.2 (sq_nonneg _)).trans (by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _))

theorem wall_ratio (ht : t ∈ arc a i) (hs : |a.o.s t| ≤ width a i) :
    (|a.o.j t|+a.o.R t*cosh (a.o.s t))/√(a.o.e t) ≤ 2*small a i := by
  obtain ⟨hj,hw⟩ := wall_bounds ht hs
  rw [div_le_iff₀ (sqrt_pos.mpr (positive (active ht)))]
  linarith only [hj,hw]

theorem oriented (ht : t ∈ arc a i) (hu : u ∈ arc a i)
    (hs : dir a i*a.o.s t < dir a i*a.o.s u) : t < u :=
  (sweep a i).lt_iff_lt ht hu |>.mp hs

theorem windows (hi : 0 < i) (hw : 0 < width a i) {θ : ℝ}
    (ha : |Taub.offset θ| < width a i) :
    ∃ l ∈ arc a i, ∃ m ∈ arc a i, ∃ u ∈ arc a i,
      l < m ∧ m < u ∧ a.o.s l = -(dir a i*width a i) ∧ Taub.ξ (a.o.s m) θ = 0 ∧
      a.o.s u = dir a i*width a i ∧ a.o.p m ≠ 0 := by
  have h₁ : |dir a i*width a i| = width a i := (abs_dir ..).trans (abs_of_pos hw)
  obtain ⟨l,⟨hl,h₁'⟩,_⟩ := unique hi hw (le_of_eq ((abs_neg _).trans h₁))
  obtain ⟨m,⟨hm,h₂⟩,_⟩ := unique hi hw (le_trans (abs_neg _).le ha.le)
  obtain ⟨u,⟨hu,h₃⟩,_⟩ := unique hi hw h₁.le
  have hs : |a.o.s m| < width a i := by rw [h₂,abs_neg]; exact ha
  have hv := abs_lt.mp ((abs_dir a i _).trans_lt hs)
  have hd : dir a i*dir a i = 1 := by rcases (orientation a i).1 with h|h <;> simp [h]
  refine ⟨l,hl,m,hm,u,hu,oriented hl hm ?_,oriented hm hu ?_,h₁',
    by rw [Taub.ξ,h₂,neg_add_cancel],h₃,nonzero hw hm hs.le⟩
  · rw [h₁',mul_neg,← mul_assoc,hd,one_mul]
    exact hv.1
  rw [h₃,← mul_assoc,hd,one_mul]
  exact hv.2

end
end Tidal.Surge
