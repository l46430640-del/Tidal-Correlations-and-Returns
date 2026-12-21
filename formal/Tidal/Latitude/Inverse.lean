import Tidal.Near.Value

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

/-- Compactify the inverse using the symmetry between q and 1/q. -/
def shape {R : Type} [Field R] (q : R) := Pencil.index (1+q*(1+q)) (q*(1+q))

section
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {x y : R}

theorem symmetry (hx : 0 < x) : shape (1/x) = shape x := by
  unfold shape Pencil.index
  field_simp
  ring

theorem increasing : StrictMonoOn (shape (R := R)) (Icc 0 1) := by
  intro x hx y hy hxy
  let A := x*(1+x)
  let B := y*(1+y)
  have h0 : 0 ≤ A := mul_nonneg hx.1 (by linarith [hx.1])
  have h1 : A < B := by unfold A B; nlinarith [hx.1]
  have h2 : B ≤ 2 := by unfold B; nlinarith [hy.1,hy.2]
  have h3 : 0 < B := h0.trans_lt h1
  have h4 : 0 ≤ A*B := mul_nonneg h0 h3.le
  have h5 : A*B < 4 := by nlinarith
  have h6 : A^2*B^2-3*A*B-(A+B) < 0 := by
    linarith only [mul_le_mul_of_nonneg_right h5.le h4,
      mul_le_mul_of_nonneg_left h2 h0,mul_lt_mul_of_pos_right (h1.trans_le h2) h3]
  change 27*A^2/(4*(1+A)^3) < 27*B^2/(4*(1+B)^3)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr h1) h6]

end

def compact := Function.invFunOn Ranks.Kasner (Icc (0:ℝ) 1)
def recover (S : ℝ) := 1/compact S

theorem decoded (hs : z ∈ Icc (0:ℝ) 1) :
    compact z ∈ Icc (0:ℝ) 1 ∧ Ranks.Kasner (compact z) = z := by
  apply Function.invFunOn_pos
  have hh : ContinuousOn Ranks.Kasner (Icc (0:ℝ) 1) := by
    intro x hx
    have := hx.1
    unfold Ranks.Kasner
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  exact intermediate_value_Icc zero_le_one hh (by norm_num [Ranks.Kasner]; exact hs)

theorem recover_shape (hu : 1 ≤ u) : recover (Ranks.Kasner u) = u := by
  have hp := zero_lt_one.trans_le hu
  have hm : 1/u ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hu⟩
  have he : Ranks.Kasner (1/u) = Ranks.Kasner u := symmetry hp
  have hh : Ranks.Kasner u ∈ Icc (0:ℝ) 1 := by
    rw [← he]
    have hl := increasing.monotoneOn (left_mem_Icc.mpr zero_le_one) hm hm.1
    have hr := increasing.monotoneOn hm (right_mem_Icc.mpr zero_le_one) hm.2
    rw [show shape (0:ℝ) = 0 by norm_num [shape,Pencil.index]] at hl
    rw [show shape (1:ℝ) = 1 by norm_num [shape,Pencil.index]] at hr
    exact ⟨hl,hr⟩
  obtain ⟨hl,hz⟩ := decoded hh
  have hd := increasing.injOn hl hm (hz.trans he.symm)
  rw [recover,hd,one_div_one_div]

end
end Tidal.Latitude
