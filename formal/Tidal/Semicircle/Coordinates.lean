import Tidal.Semicircle.Axes

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

open Tidal.Frame Tides Expansion
variable {r : Polar} {p : Fin 8 → ℝ}

abbrev Coordinates := Fin 8 → ℝ

def read (H : ℝ) (r : Polar) : Coordinates :=
  ![r.n/H,r.D/H,r.H/H,r.P/H,r.J/H,r.C/H,r.h,r.ζ]

def ideal (c s a b v h z : ℝ) : Coordinates :=
  ![density c s a b,twist c s a b,1,v,0,0,h,z]

def model (w : Train) (i : ℕ) (t θ c s : ℝ) :=
  ideal c s (upper w.o (w.z i)/w.H i) (lower w.o (w.z i)/w.H i)
    (w.o.p (w.z i)/w.H i) (tilt (w.o.s t) θ) (spin (w.o.s t) θ)

theorem bound (hc : c^2+s^2 = 1) (w : Train) (i : ℕ) (t θ : ℝ) :
    ‖model w i t θ c s‖ ≤ 1 := by
  let a := upper w.o (w.z i)/w.H i
  let b := lower w.o (w.z i)/w.H i
  have hp := (w.vpos i).trans (w.vlt i)
  have ha : 0 < a := div_pos (positive_upper (w.starts _)) hp
  have hb : 0 < b := div_pos (roots (w.starts _)).1 hp
  have he : a+b = 1 := by
    rw [show a+b = _ from (add_div ..).symm,(roots (w.starts _)).2.2.2.1]
    exact div_self hp.ne'
  have h₁ : |density c s a b| ≤ 1 := by
    unfold density
    rw [abs_of_nonneg (by positivity)]
    linarith only [hc,mul_le_of_le_one_left (sq_nonneg c) (show a ≤ 1 by linarith only [he,hb]),
      mul_le_of_le_one_left (sq_nonneg s) (show b ≤ 1 by linarith only [he,ha])]
  have h₂ : |twist c s a b| ≤ 1 := by
    rw [show twist c s a b = (a-b)*(2*c*s) by unfold twist; ring,abs_mul]
    refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · rw [abs_le]
      constructor <;> linarith only [he,ha,hb]
    rw [abs_le]
    constructor <;> linarith only [hc,sq_nonneg (c-s),sq_nonneg (c+s)]
  have h₃ : |w.o.p (w.z i)/w.H i| ≤ 1 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact (w.vlt i).le
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
  change ‖ideal c s a b _ _ _ j‖ ≤ 1
  rw [abs_div] at h₃
  fin_cases j <;> simp [ideal,h₁,h₂,h₃,tilt_le,spin_le]

def flat (p : Coordinates) : Coordinates :=
  ![p 0,p 1,p 2,p 3,0,0,p 6,p 7]

theorem Sector.sample (h : Sector w i t η) (hp : Principal w.o t c s) (θ : ℝ) :
    let p := read (w.H i) (pose w.o t θ)
    let q := model w i t θ c s
    ‖p-q‖ ≤ 2*η ∧ ‖flat p-q‖ ≤ 2*η^2 ∧ |p 4| ≤ 2*η ∧ |p 5| ≤ 2*η := by
  dsimp only
  have hh := (w.vpos i).trans (w.vlt i)
  have hu := h.small.1
  have hy : η^2 ≤ η := by rw [sq]; exact mul_le_of_le_one_left hu h.small.2
  have hv := mul_le_mul_of_nonneg_right (w.vlt i).le (sq_nonneg η)
  have he := h.spectrum.2.trans hv
  have hl : |w.o.h t-w.H i| ≤ w.H i*η^2 := by linarith only [he,abs_nonneg (w.o.h t-w.H i)]
  have hx : w.o.h t ≤ 2*w.H i := by
    linarith only [(abs_le.mp hl).2,mul_le_of_le_one_right hh.le (hy.trans h.small.2)]
  have hw := h.size_wall
  have hW : upperWall w.o t ≤ 2*w.H i*η :=
    hw.2.trans (mul_le_mul_of_nonneg_right
      (((sqrt_lt' (w.o.hpos (active h.time))).mpr (w.o.e_lt (active h.time))).le.trans hx) hu)
  have limit (x : ℝ) (hx : |x| ≤ w.H i*η^2) : |x/w.H i| ≤ 2*η^2 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    linarith only [hx,abs_nonneg x]
  obtain ⟨hn,hd⟩ := change hp (active h.time) (w.starts i)
  have h₁ := limit _ (hn.trans hl)
  have h₂ := limit _ (hd.trans hl)
  have h₃ := limit _ hl
  have h₄ := limit _ (h.speed.2.trans hv)
  rw [sub_div,show density c s _ _ /w.H i =
    density c s (upper w.o (w.z i)/w.H i) (lower w.o (w.z i)/w.H i) by unfold density; ring] at h₁
  rw [sub_div,show twist c s _ _ /w.H i =
    twist c s (upper w.o (w.z i)/w.H i) (lower w.o (w.z i)/w.H i) by unfold twist; ring] at h₂
  rw [sub_div,div_self hh.ne'] at h₃
  rw [sub_div] at h₄
  have h₅ : |w.o.j t/w.H i| ≤ 2*η := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,mul_right_comm]
    exact hw.1.trans hW
  have h₆ : |w.o.R t*cosh (w.o.s t)/w.H i| ≤ 2*η := by
    rw [abs_div,abs_of_pos hh,abs_of_nonneg (mul_pos (w.o.rpos (active h.time)) (cosh_pos _)).le,div_le_iff₀ hh,mul_right_comm]
    exact hW
  refine ⟨?_,?_,h₅,h₆⟩
  · have h₂' := mul_le_mul_of_nonneg_left hy zero_le_two
    have g₁ := h₁.trans h₂'
    have g₂ := h₂.trans h₂'
    have g₃ := h₃.trans h₂'
    have g₄ := h₄.trans h₂'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [abs_div] at h₅
    rw [abs_div,abs_mul] at h₆
    fin_cases j <;> simp [read,pose,model,ideal,g₁,g₂,g₃,g₄,h₅,h₆,hu]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  fin_cases j <;> simp [flat,read,pose,model,ideal,h₁,h₂,h₃,h₄] <;> positivity

end
end Tidal.Semicircle
