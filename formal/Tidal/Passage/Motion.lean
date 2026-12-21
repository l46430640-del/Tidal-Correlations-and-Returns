import Tidal.Passage.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}
open Rigidity

namespace Site
variable (h : Site a i t)
include h

omit h in
theorem drift_rate (hs : |v| ≤ b* |a.o.p t| * |sin θ|) :
    |dir a i*(v*spin (a.o.s t) θ/cone (a.o.s t) θ)| ≤
      b*(|a.o.p t| * spin (a.o.s t) θ^2) := by
  have hc := cone_pos (a.o.s t) θ
  rw [abs_dir,spin,abs_div,abs_of_pos hc,abs_mul,abs_div,abs_of_pos hc]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (div_nonneg (abs_nonneg _) hc.le)) hc.le).trans_eq
  field_simp
  rw [sq_abs]

theorem short : a.o.R t ≤ 2*small a i* |a.o.p t| := by
  have hr := a.o.rpos h.active
  have hw : a.o.R t ≤ Rigidity.wall a.o t := le_mul_of_one_le_right hr.le (one_le_cosh _)
  have hp := (mul_le_mul_of_nonneg_right h.late h.unit.le)
  have hs : √(a.o.e t) ≤ 2* |a.o.p t| := by linarith only [hp,h.missing,h.unit]
  linarith only [hw,h.wall.2,mul_le_mul_of_nonneg_left hs (show 0 < small a i from exp_pos _).le]

theorem along {γ : ℝ → ℝ} (hγ : HasDerivAt γ v t)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hs : |v| ≤ b* |a.o.p t| * |sin (γ t)|) :
    ∃ d e, HasDerivAt (fun u => frozen a i (γ u) u) d t ∧
      HasDerivAt (fun u => level a i (γ u) u) e t ∧
      |action a.o (γ t) t-d| ≤ (16*err a i+2*b)*e := by
  let x := level a i (γ t) t
  let r := a.v i/gate (a.H i) (a.v i) x
  let z := |a.o.p t| * spin (a.o.s t) (γ t)^2
  let m := dir a i*(v*spin (a.o.s t) (γ t)/cone (a.o.s t) (γ t))
  have he : HasDerivAt (fun u => level a i (γ u) u) (z+m) t := by
    have hq := (dtilt (a.o.flow _ h.active).hs hγ).const_mul (dir a i)
    rw [mul_add,← mul_assoc,h.sign] at hq
    exact hq
  have hx : |x| ≤ 1 := level_bound ..
  have hf := (control a i hx).comp t he
  have hl := potential_pos a i hx
  have hr : |r| ≤ 1 := by
    have hh := ((a.vpos i).trans (a.vlt i)).trans_le hl
    rw [abs_of_pos (div_pos (a.vpos i) hh),div_le_one hh]
    exact (a.vlt i).le.trans hl
  refine ⟨_,_,hf,he,?_⟩
  have hd : |m| ≤ b*z := drift_rate (i := i) hs
  have hu : 0 ≤ z := by unfold z; positivity
  have hw : z ≤ 2*(z+m) := by linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_right hb' hu]
  change |action a.o (γ t) t-r*(z+m)| ≤ _
  rw [mul_add,← sub_sub]
  refine (abs_sub ..).trans ?_
  rw [abs_mul]
  have hc : |action a.o (γ t) t-r*z| ≤ 8*err a i*z := (h.tolerance _).2
  linarith only [hc,mul_le_mul hr hd (abs_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_left hw hb,mul_le_mul_of_nonneg_left hw (err_pos a i).le]

end Site

end
end Tidal.Passage
