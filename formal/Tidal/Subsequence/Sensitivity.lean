import Tidal.Subsequence.Align
import Tidal.Fluctuation.Pair

open Set Filter Topology Real
namespace Tidal.Subsequence
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation
open scoped ENNReal Classical

variable {n m : ℕ} {f : ℕ → ℕ}
open Fluctuation

theorem Fits.sample (hf : Fits n m f) (x y : ℝ) :
    ∑ i ∈ Finset.range m, loss (gaussMap^[f i] x) (gaussMap^[f i] y) ≤ hamming n x y := by
  have h : (Finset.range m).image f ⊆ Finset.range n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hf.2 _ (Finset.mem_range.mp hj))
  unfold hamming
  have hv := Finset.sum_le_sum_of_subset_of_nonneg h (f := fun i =>
    loss (gaussMap^[i] x) (gaussMap^[i] y)) (by
      intros; unfold loss; split <;> simp)
  rwa [Finset.sum_image hf.1.injective.injOn] at hv

theorem increases (n : ℕ) (p q : Pair) :
    cost n q - cost n p ≤ hamming n p.1 q.1 + hamming n p.2 q.2 := by
  obtain ⟨f,g,hf,hg,he⟩ := optimal n p
  rw [cost_eq,cost_eq,sub_sub_sub_cancel_left]
  refine (sub_le_iff_le_add'.mpr (salvage q hf hg)).trans ?_
  refine le_trans ?_ (add_le_add (hf.sample p.1 q.1) (hg.sample p.2 q.2))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := he i (Finset.mem_range.mp hi)
  unfold letter at h
  simp only [mismatch,moves,Prod.map,loss,token,Prod.mk.injEq]
  split_ifs <;> grind

theorem lipschitz (n : ℕ) (x x' y y' : ℝ) :
    |cost n (x,y) - cost n (x',y')| ≤ hamming n x x' + hamming n y y' := by
  rw [abs_sub_le_iff]
  exact ⟨by rw [hamming_symm n x,hamming_symm n y]; exact increases n _ _, increases n _ _⟩

theorem measurable_cost (n : ℕ) : Measurable (cost n) := by
  let a := readout (record n)
  have eq (p : Pair) : cost n (Function.invFun a (a p)) = cost n p := by
    let q := Function.invFun a (a p)
    have he : a q = a p := Function.invFun_eq ⟨p,rfl⟩
    have hz : hamming n q.1 p.1 + hamming n q.2 p.2 = 0 := by
      unfold hamming
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      have ht : (token (gaussMap^[i] q.1),token (gaussMap^[i] q.2)) =
          (token (gaussMap^[i] p.1),token (gaussMap^[i] p.2)) :=
        congrFun he ⟨i,Finset.mem_range.mp hi⟩
      simp [loss,(Prod.mk.inj ht).1,(Prod.mk.inj ht).2]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp ((lipschitz n _ _ _ _).trans hz.le))
  rw [show cost n = (cost n ∘ Function.invFun a) ∘ a from (funext eq).symm]
  exact (measurable_of_countable _).comp (record_label n).meas

theorem sensitive (n : ℕ) : Sensitive n (1/n) (share n) := by
  refine ⟨(measurable_cost n).div_const _, share_range n,fun x x' y y' => ?_⟩
  unfold share
  rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (lipschitz n _ _ _ _) (by positivity)

end
end Tidal.Subsequence
