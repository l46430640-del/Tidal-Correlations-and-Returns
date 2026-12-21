import Tidal.Takeoff.Slice
import Tidal.Frame.Angle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Takeoff
noncomputable section
open scoped NNReal

open Real Tidal.Frame
open scoped ContDiff ENat
variable {A r s p n ν σ g θ φ : ℝ}

def circle (ν s p n θ : ℝ) : Profile
  | .f => fun x => -log (cone s (θ+ν*x))
  | .w => fun x => -p*tilt s (θ+ν*x)/n
  | .n => fun _ => n
  | .M => fun x => -ν*sinh s*tilt s (θ+ν*x)/cone s (θ+ν*x)
  | .F => fun x => p*sin (θ+ν*x)

def angle (σ θ : ℝ) := if σ = 1 then θ else θ+π

def point (A g σ θ : ℝ) : Point := (exp (-A/2),g,angle σ θ)

theorem sign_cases (h : σ^2 = 1) : σ = 1 ∨ σ = -1 := by
  exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rwa [one_pow])

theorem turn (hs : σ^2 = 1) (θ : ℝ) :
    sin (angle σ θ) = σ*sin θ ∧ cos (angle σ θ) = σ*cos θ := by
  rcases sign_cases hs with rfl|rfl <;> norm_num [angle]

theorem angle_add (σ θ x : ℝ) : angle σ (θ+x) = angle σ θ + x := by
  unfold angle; split <;> ring

theorem hyp (hs : σ^2 = 1) (A : ℝ) :
    cosh (σ*(A/4)) = exp (A/4)/2 * (1+exp (-A/2)) ∧
    sinh (σ*(A/4)) = σ * (exp (A/4)/2) * (1-exp (-A/2)) := by
  have he : exp (- (A/4)) = exp (A/4)*exp (-A/2) := by rw [← exp_add]; congr 1; ring
  rcases sign_cases hs with rfl|rfl <;>
    simp only [one_mul,neg_one_mul,cosh_neg,sinh_neg] <;>
    simp only [cosh_eq,sinh_eq,he] <;>
    constructor <;> ring

theorem polar (hs : σ^2 = 1) (A g θ : ℝ) :
    let z := point A g σ θ
    cone (σ*(A/4)) θ = exp (A/4)/2 * (cap z + back z) ∧
    tilt (σ*(A/4)) θ = σ * skew z := by
  obtain ⟨hc,hh⟩ := hyp hs A
  have he : cone (σ*(A/4)) θ =
      exp (A/4)/2 * (cap (point A g σ θ) + back (point A g σ θ)) := by
    simp only [cone,hc,hh,cap,point,back,(turn hs θ).2]
    ring
  refine ⟨he,?_⟩
  rw [tilt,he,skew]
  conv_rhs => rw [← mul_div_assoc]
  have hu : sinh (σ*(A/4)) - cos θ * cosh (σ*(A/4)) =
      exp (A/4)/2 * (σ * (cap (point A g σ θ) - back (point A g σ θ))) := by
    simp only [hc,hh,cap,point,back,(turn hs θ).2]
    linear_combination (exp (A/4)/2 * cos θ * (1+exp (-A/2))) * hs
  rw [hu,mul_div_mul_left _ _ (by positivity)]

theorem circle_eq (hs : σ^2 = 1) (hn : n ≠ 0) (ν A g θ : ℝ) :
    circle ν (σ*(A/4)) (-σ*n*g) n θ = radial ν A n (point A g σ θ) := by
  funext j x
  have hx : shift ν (point A g σ θ) x = point A g σ (θ+ν*x) := by
    simp [shift,point,angle_add]
  obtain ⟨hc,ht⟩ := polar hs A g (θ+ν*x)
  let z := point A g σ (θ+ν*x)
  have hz : cap z + back z ≠ 0 := by
    have hp := (cone_pos (σ*(A/4)) (θ+ν*x)).ne'
    rw [hc] at hp
    exact right_ne_zero_of_mul hp
  cases j with
  | f =>
    simp only [circle,radial,row,hx,hc,height]
    rw [log_mul (by positivity) hz,log_div (exp_ne_zero _) (by norm_num),log_exp]
    ring
  | w =>
    simp only [circle,radial,row,hx,ht,speed]
    change _ = g * skew z
    field_simp
    linear_combination g * skew z * hs
  | n => rfl
  | F =>
    simp only [circle,radial,row,hx]
    simp only [second,point,(turn hs _).1]
    ring
  | M =>
    simp only [circle,radial,row,hx,hc,ht,first,(hyp hs A).2]
    change _ = -ν*(1-exp (-A/2))*skew z / (cap z + back z)
    conv_rhs => rw [← mul_div_mul_left _ _ (show exp (A/4)/2 ≠ 0 by positivity)]
    congr 1
    linear_combination -ν*(exp (A/4)/2)*(1-exp (-A/2))*skew z * hs

end
end Tidal.Takeoff
