import Tidal.Polarity.Difference
import Mathlib.Topology.Algebra.Order.Floor

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
variable {f : Bool × ℝ → ℝ} {C : ℝ}

def Regular (f : Bool × ℝ → ℝ) := ∀ b : Bool, ∀ᵐ x ∂gaussMeasure,
  ContinuousAt (fun y => f (b,y)) x

theorem fixed (hx : Point x) : ∀ᶠ y in 𝓝 x, digit y 0 = digit x 0 := by
  have hr : 1/x = (digit x 0:ℝ)+gaussMap x := hx.reciprocal 0
  have hh : gaussMap x ∈ Ioo (0:ℝ) 1 := (hx.iter 1).1
  have hv : ContinuousAt (fun t : ℝ => 1/t) x :=
    continuousAt_const.div continuousAt_id hx.1.1.ne'
  have he : 1/x ∈ Ioo (digit x 0:ℝ) (digit x 0+1) := by
    rw [hr]; exact ⟨lt_add_of_pos_right _ hh.1,add_lt_add_right hh.2 _⟩
  filter_upwards [hv (Ioo_mem_nhds he.1 he.2)] with y hy
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hy.1.le)).mpr ⟨hy.1.le,hy.2⟩

theorem map_cont (hx : Point x) : ContinuousAt gaussMap x := by
  have ht : 0 < Int.fract (1/x) := (hx.iter 1).1.1
  exact (continuousAt_fract (show 1/x ≠ ⌊1/x⌋ from (sub_pos.mp ht).ne')).comp
    (continuousAt_const.div continuousAt_id hx.1.1.ne')

theorem Regular.next (hr : Regular f) : Regular (f ∘ step) := by
  intro b
  have h := measurePreserving_gaussMap.quasiMeasurePreserving.ae (ae_all_iff.mpr hr)
  filter_upwards [gaussMeasure_absolutelyContinuous.ae_le point_ae,h] with x hx hf
  apply ((hf (side b (digit x 0))).comp (map_cont hx)).congr
  filter_upwards [fixed hx] with y hy
  simp [step,hy]

theorem Regular.iter (hr : Regular f) (k : ℕ) : Regular (f ∘ step^[k]) := by
  induction k with
  | zero => exact hr
  | succ k ih => rw [Function.iterate_succ]; exact ih.next

theorem Regular.block (hr : Regular f) (n : ℕ) (b : Bool) :
    ∀ᵐ x ∂gaussMeasure, ContinuousAt (fun y => avg step f n (b,y)) x := by
  filter_upwards [ae_all_iff.mpr fun k => hr.iter k b] with x hx
  simp only [formula]
  unfold ContinuousAt at hx ⊢
  exact (tendsto_finsetSum (Finset.range n) fun k _ => hx k).div_const (n:ℝ)

theorem Regular.diff (hr : Regular f) (n : ℕ) :
    ∀ᵐ x ∂gaussMeasure, ContinuousAt (difference f n) x := by
  filter_upwards [hr.block n false,hr.block n true] with x ha hb
  exact (ha.sub continuousAt_const).abs.max (hb.sub continuousAt_const).abs

end
end Tidal.Polarity
