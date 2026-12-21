import Tidal.Aperture.Fraction
import Tidal.Aperture.Expansion

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

def spans (a : Train) (i : ℕ) (u v : ℝ) :=
  ∫ θ in angle (width a i) u..angle (width a i) v,
    count a.o (outgoing a i) (turn (dir a i) θ)

def spanScale (a : Train) (i : ℕ) :=
  exp (-width a i)*(a.o.h (outgoing a i)/a.o.R (outgoing a i))

theorem count_cont (ht : o.a ≤ t) (d : ℝ) :
    Continuous (fun θ => count o t (turn d θ)) := by
  have hh : Continuous (turn d) := by
    change Continuous (fun θ => turn d θ)
    by_cases he : d = 1
    · simp only [turn,if_pos he]
      exact continuous_id
    simp only [turn,if_neg he]
    fun_prop
  simp only [count_eq ht,tilt,div_eq_mul_inv]
  have he : Continuous (fun θ => (cone (o.s t) (turn d θ))⁻¹) :=
    (by unfold cone; fun_prop : Continuous (fun θ => cone (o.s t) (turn d θ))).inv₀
      fun _ => (cone_pos ..).ne'
  fun_prop

theorem span_bounds (h : Band a i) (hv : u ≤ v) :
    let t := outgoing a i
    let L := (angle (width a i) v-angle (width a i) u)*(a.o.h t/a.o.R t/2)
    L ≤ spans a i u v ∧ spans a i u v ≤ 3*L := by
  have ha : angle (width a i) u ≤ angle (width a i) v := by
    unfold angle
    exact mul_le_mul_of_nonneg_left (arctan_mono (mul_le_mul_of_nonneg_left hv (exp_pos _).le))
      two_pos.le
  have ht := h.right.1.active
  have hf := count_cont ht (dir a i)
  have hl := intervalIntegral.integral_mono_on (μ := volume) ha
    intervalIntegrable_const (hf.intervalIntegrable ..) (fun _ _ => (bounds ht _).1)
  have hr := intervalIntegral.integral_mono_on (μ := volume) ha
    (hf.intervalIntegrable ..) intervalIntegrable_const (fun _ _ => (bounds ht _).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl hr
  exact ⟨hl,hr.trans (le_of_eq (by ring))⟩

theorem spans_grow (a : Train) : Tendsto (spanScale a) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_exp_atTop.comp ((tall a).const_mul_atTop
    (by norm_num : (0:ℝ)<3)))
  filter_upwards [bands a] with i hi
  change exp (3*width a i) ≤ _
  rw [spanScale,show 3*width a i = -width a i+4*width a i by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (separation hi.right.1.arc) (exp_pos _).le

theorem many (a : Train) (h : u < v) :
    Tendsto (fun i => spans a i u v) atTop atTop := by
  have hf := ((arc_limit u v).comp (tall a)).div_const 2
  apply tendsto_atTop_mono' atTop _ (hf.pos_mul_atTop
    (by have := sub_pos.mpr h; positivity) (spans_grow a))
  filter_upwards [bands a] with i hi
  apply le_trans _ (span_bounds hi h.le).1
  dsimp only [spanScale,Function.comp_apply]
  rw [exp_neg]
  have := exp_pos (width a i)
  exact le_of_eq (by field_simp)

end
end Tidal.Aperture
