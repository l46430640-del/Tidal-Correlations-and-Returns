import Tidal.Calibration.Series

open Set Filter Topology Real
namespace Tidal.Calibration
noncomputable section
open Tidal.Pencil
open scoped Classical

/-! The early and late real-axis readings form a graph with
uniformly bounded slope even at the cubic pole. Write u = q^2
and x = 1/(u-1) to turn the graph into a polynomial curve. -/

variable {x y u v : ℝ}

def early (x : ℝ) := 27/4 * (x^3 + 2*x^2 + x)
def late (x : ℝ) := 27/4 * (x^3 + x^2)

theorem polynomial (hu : u ∈ Ioc (1:ℝ) 4) :
    let x := 1/(u-1)
    1/3 ≤ x ∧ -hit u = early x ∧ era u = late x := by
  have h := sub_pos.mpr hu.1
  dsimp only
  refine ⟨one_div_le_one_div_of_le h (by linarith [hu.2]),?_,?_⟩
  · unfold hit early
    field_simp
    ring
  unfold era late
  field_simp
  ring

theorem secant (hx : 1/3 ≤ x) (hy : 1/3 ≤ y) :
    |late x-late y| ≤ |early x-early y| ∧ |early x-early y| ≤ 8/3 * |late x-late y| := by
  let s := x+y
  let z := x^2+x*y+y^2
  have hs : 2/3 ≤ s := by unfold s; linarith
  have hz : 1/3 ≤ z := by
    unfold z
    nlinarith [mul_le_mul hx hy (by norm_num) (by linarith)]
  have ha : late x-late y = 27/4*(x-y)*(z+s) := by unfold late z s; ring
  have hb : early x-early y = 27/4*(x-y)*(z+2*s+1) := by unfold early z s; ring
  rw [ha,hb,abs_mul,abs_mul (27/4*(x-y)) (z+2*s+1),
    abs_of_pos (by linarith : 0 < z+s),abs_of_pos (by linarith : 0 < z+2*s+1),mul_left_comm (8/3:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)⟩

theorem stable (hu : u ∈ Ioc (1:ℝ) 4) (hv : v ∈ Ioc (1:ℝ) 4) :
    |era u-era v| ≤ |hit u-hit v| ∧ |hit u-hit v| ≤ 8/3 * |era u-era v| := by
  obtain ⟨hx,hx',hx''⟩ := polynomial hu
  obtain ⟨hy,hy',hy''⟩ := polynomial hv
  have h := secant hx hy
  rwa [← hx',← hy',← hx'',← hy'',neg_sub_neg,abs_sub_comm (hit v)] at h

end
end Tidal.Calibration
