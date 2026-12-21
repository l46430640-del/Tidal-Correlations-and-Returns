import Tidal.Ribbon.Fan

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
open Areal

structure Bounds (a b C : ℝ) : Prop where
  heat : 1 ≤ C
  speed : 0 < a
  mass : 0 < b
  unit : b ≤ 1
  lower : 16*C*b ≤ a^2

def Fits (a C : ℝ) (D : Datum) : Prop :=
  2*a ≤ D 0 ∧ 0 < D 1 ∧ State.h (launch 0 D) ≤ C

structure Width (a b C r : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ log 2
  time : r+constant C*r ≤ b
  move : constant C*r ≤ a/2

def inside (r : ℝ) (K : Set Datum) (v : Screen) := v 0 ∈ Ioo 0 r ∧ tail v ∈ K

theorem Width.exists (h : Bounds a b C) : ∃ r, Width a b C r := by
  have hc := one_pos.trans_le h.heat
  have hd : 0 < constant C := by unfold constant; positivity
  have hb := h.mass
  have ha := h.speed
  obtain ⟨r,hr,he⟩ := exists_between (lt_min (log_pos (show (1:ℝ)<2 by norm_num))
    (lt_min (show 0 < b/(1+constant C) by positivity) (show 0 < (a/2)/constant C by positivity)))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ (by positivity),lt_div_iff₀ hd] at he
  exact ⟨r,hr,he.1.le,by linarith [he.2.1],by linarith [he.2.2]⟩

theorem volume_start (h : Fits a C D) (T : ℝ) :
    State.h (launch T D) ≤ C ∧ D 1 ≤ C := by
  have hh : State.h (launch T D) = State.h (launch 0 D) := by
    simp [State.h,State.j,launch,State.n,State.φ]
  exact ⟨hh.trans_le h.2.2,(show D 1 = State.n (launch 0 D) by
    simp [State.n,launch,exp_log h.2.1]).trans_le ((State.n_le _).trans h.2.2)⟩

theorem half (hs : s ≤ log 2) : 1/2 ≤ exp (-s) := by
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hs).trans_eq (exp_log two_pos))

theorem mass_lower (h : Bounds a b C) (hh : State.h x ≤ C) (hp : a/2 ≤ x 2) :
    b ≤ State.n x := by
  have hc := one_pos.trans_le h.heat
  have hn : 0 < State.n x := exp_pos _
  have hf : 0 < State.φ x := exp_pos _
  apply le_of_mul_le_mul_left _ (show 0 < 16*C by positivity)
  linarith only [State.constraint x,h.lower,sq_nonneg (State.j x),hf,sq_nonneg (State.n x),
    pow_le_pow_left₀ (half_pos h.speed).le hp 2,mul_le_mul_of_nonneg_right hh hn.le]

structure Crossing (x : State) (T a C r : ℝ) : Prop where
  heat : State.h x ≤ C
  start : x 0 ∈ Ico T (T+r)
  axial : a ≤ x 2
  node : x 1 = 0

theorem beginAt (h : Bounds a b C) (w : Width a b C r)
    (hv : v 0 ∈ Ioo 0 r) (hf : Fits a C (tail v)) (T : ℝ) : Crossing (fan T v) T a C r := by
  refine ⟨?_,⟨le_add_of_nonneg_right hv.1.le,add_lt_add_right hv.2 _⟩,?_,rfl⟩
  · rw [fan,energy]
    exact (mul_le_of_le_one_left (State.hpos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hv.1.le))).trans (volume_start hf T).1
  have he : 2*a ≤ v 1 := hf.1
  have ha := h.speed
  change a ≤ exp (-v 0)*v 1
  linarith only [mul_le_mul (half (hv.2.le.trans w.small)) he (by positivity) (exp_pos _).le]

end
end Tidal.Ribbon
