import Tidal.Passage.Integral

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

theorem variation {s : ℝ} {f g z : ℝ → ℝ} (ht : s ≤ t) (hc : ContinuousOn f (Icc s t))
    (hd : ∀ u ∈ Icc s t, ∃ d e, HasDerivAt g d u ∧ HasDerivAt z e u ∧ |f u-d| ≤ w*e) :
    |(∫ u in s..t, f u)-(g t-g s)| ≤ w*(z t-z s) := by
  let F := primitive s (fun u => f (min t u))
  have he : ContinuousOn (fun u => f (min t u)) (Ici s) := hc.comp
    (continuous_const.min continuous_id).continuousOn fun _ hu => ⟨le_min ht hu,min_le_left ..⟩
  have hs : F s = 0 := by simp [F,primitive]
  have hv : F t = ∫ u in s..t, f u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le ht] at hu
    simp only [max_eq_right hu.1,min_eq_right hu.2]
  have ha := Liouville.variation (f := fun u => F u-g u) (g := fun u => -(w*z u))
    ht fun u hu => by
      obtain ⟨d,e,h₁,h₂,h₃⟩ := hd _ hu
      have hh : HasDerivAt F (f u) u := by
        simpa only [min_eq_right hu.2] using primitive_deriv he hu.1
      exact ⟨_,_,hh.sub h₁,(h₂.const_mul w).neg,by rwa [neg_neg]⟩
  rw [abs_sub_comm,hv,hs] at ha
  rw [show (∫ u in s..t, f u)-(g t-g s) =
      ((∫ u in s..t, f u)-g t)-(0-g s) by ring]
  linarith only [ha]

theorem potential_close (a : Train) (i : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |potential a i x-potential a i y| ≤ |x-y| := by
  have hh := (a.vpos i).trans (a.vlt i)
  have hb (s : ℝ) (hs : |s| ≤ 1) : |a.v i/gate (a.H i) (a.v i) s| ≤ 1 := by
    have hm := potential_pos a i hs
    rw [abs_of_pos (div_pos (a.vpos i) (hh.trans_le hm)),div_le_one (hh.trans_le hm)]
    exact (a.vlt i).le.trans hm
  have hv (z : ℝ) (hz : z ∈ uIcc y x) :=
    control a i (show |z| ≤ 1 from abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp hx) hz))
  obtain ⟨z,hz,hf⟩ := Pulse.mean (t := y) (u := x) hv
  rw [hf,abs_mul]
  first
  | exact mul_le_of_le_one_left (abs_nonneg _) (hb z (abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp hx) hz)))
  | exact mul_le_of_le_one_right (abs_nonneg _) (hb z (abs_le.mpr
      (uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp hx) hz)))

end
end Tidal.Passage
