import Tidal.Resolution.Density
import Tidal.Echo.Insertion

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal
open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

open Echo (Pulse Good add step next_bit next_digit)

variable {x y u : ℝ} {n d : ℕ}

theorem high (hd : 3 ≤ d) (hu : u ∈ Ioo (0:ℝ) 1) :
    Good (add d u) ∧ bit (add d u) = true := by
  have hm := (step (show 1 ≤ d by omega) hu).1
  have h₁ := Fluctuation.mark
  have h₂ : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hv : add d u < median := by
    rw [← one_div_lt_one_div h₁.1 hm.1,h₁.2.2]
    simp only [add,gaussInv,one_div_one_div]
    linarith only [h₂,h₁.2.1,hu.1]
  exact ⟨⟨hm,hv.ne⟩,decide_eq_true hv⟩

theorem Swap.silent (h : Swap x y n d) (hd : 3 ≤ d) : Pulse n 0 x y := by
  obtain ⟨w,rfl,hw,u,hu,rfl,rfl⟩ := h
  have h₁ := high hd hu
  have h₂ := high (show 3 ≤ d+1 by omega) hu
  have h₃ := h₁.2.trans h₂.2.symm
  have ht : Pulse 0 0 (add d u) (add (d+1) u) := by
    obtain ⟨_,ha,hb⟩ := step (show 1 ≤ d by omega) hu
    obtain ⟨_,hc,he⟩ := step (show 1 ≤ d+1 by omega) hu
    refine ⟨.inl (by simp only [ha,hc]),?_,?_⟩
    · rintro (_|i) hi
      · exact False.elim (hi rfl)
      rw [next_digit,next_digit,hb,he]
    rintro (_|i)
    · change bit (add d u) ≠ bit (add (d+1) u) ↔ _
      simp [h₃]
    rw [next_bit,next_bit,hb,he]
    simp
  have he := (Echo.extend hw h₁.1 h₂.1 ht h₃).2.2.2
  rw [zero_add] at he
  exact he

theorem tail_gap (hd : 3 ≤ d) (hu : u ∈ Ioo (0:ℝ) 1) :
    |add d u-add (d+1) u| ≤ 1/(d:ℝ)^2 := by
  have hp : 0 < (d:ℝ) := by positivity
  have ht := hu.1
  have h₁ : add d u-add (d+1) u = 1/(((d:ℝ)+u)*(d+1+u)) := by
    simp only [add,gaussInv,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [h₁,abs_of_pos (by positivity)]
  rw [sq]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (by linarith) (by linarith) hp.le (by positivity))

theorem Swap.distance (h : Swap x y n d) (hd : 3 ≤ d) :
    |gaussMap^[n] x-gaussMap^[n] y| ≤ 1/(d:ℝ)^2 := by
  obtain ⟨w,rfl,hw,u,hu,rfl,rfl⟩ := h
  change |gaussMap^[w.length] (gaussWord w (add d u))-
    gaussMap^[w.length] (gaussWord w (add (d+1) u))| ≤ _
  rw [Deviation.cancel_word w hw (high hd hu).1.1,
    Deviation.cancel_word w hw (high (show 3 ≤ d+1 by omega) hu).1.1]
  exact tail_gap hd hu

theorem agreement (hx : Point x) (hy : Point y) (hh : Pulse n 0 x y) :
    Agree n x y := by
  intro j hj
  apply PNat.eq
  rw [hx.nat_digit,hy.nat_digit]
  exact hh.2.1 j (by omega)

theorem close (hx : Point x) (hy : Point y) (ht : Swap x y n d ∨ Swap y x n d)
    (hd : 3 ≤ d) : Pulse n 0 x y ∧ Q x n ^ 2*|x-y| ≤ 1/(d:ℝ)^2 := by
  have hp : Pulse n 0 x y := ht.elim (fun h => h.silent hd) (fun h => (h.silent hd).symm)
  refine ⟨hp,?_⟩
  have he := (Watch.expansion_bounds hx hy (agreement hx hy hp)).1
  rw [Watch.time,two_mul,exp_add,exp_log (Q_pos _ _),← sq] at he
  refine he.trans (ht.elim (fun h => h.distance hd) ?_)
  intro h
  rw [abs_sub_comm]
  exact h.distance hd

end
end Tidal.Resolution
