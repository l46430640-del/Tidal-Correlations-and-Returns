import Tidal.MotionPeak.Derivative

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

open Axis

theorem connection (ha : Tail o C) (ht : o.a ≤ t) (θ : ℝ) (i j k : Axis) :
    |gamma (pose o t θ).rates i j k| ≤ 3 := by
  obtain ⟨hn,hD,hH,hP,hJ⟩ := weak ha ht
  have hh := tilt_le (o.s t) θ
  have hz := spin_le (o.s t) θ
  have mul {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 :=
    (abs_mul x y).le.trans (mul_le_one₀ hx (abs_nonneg _) hy)
  have h₁ := mul hP hh
  have h₂ := mul hP hz
  have h₃ := mul hJ hh
  have h₄ := mul hJ hz
  have hl : |o.n t + -o.p t*tilt (o.s t) θ/2| ≤ 3 := by
    refine (abs_add_le ..).trans ?_
    rw [abs_div,abs_mul,abs_neg,← abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hn,h₁]
  have ht' : |o.h t + -o.p t*tilt (o.s t) θ/2 - o.n t| ≤ 3 := by
    apply (abs_sub ..).trans
    apply (add_le_add_left (abs_add_le ..) _).trans
    rw [abs_div,abs_mul,abs_neg,← abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hn,hH,h₁]
  simp only [neg_mul,neg_div] at hl ht'
  cases i <;> cases j <;> cases k <;>
    simp only [gamma,tr,Polar.rates,pose,abs_neg,abs_zero,abs_sub_comm (o.n t),
      neg_mul,neg_div] <;> first | exact hl | exact ht' | norm_num
  all_goals
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith only [hD,h₁,h₂,h₃,h₄]

theorem boost_bound (ha : Tail o C) (ht : o.a ≤ t) (θ : ℝ)
    {b : Velocity} (hb : b.unit) (i : Axis) :
    |acceleration (pose o t θ).rates b i| ≤ 48*b.G^2 := by
  have aux (j : Axis) : |b.atAxis j| ≤ b.G := by
    obtain ⟨_,hx,hy,hv⟩ := Velocity.spatial hb
    cases j
    · exact (abs_of_pos hb.1).le
    · exact hx.le
    · exact hy.le
    · exact hv.le
  have sum (f : Axis → ℝ) {B : ℝ} (hf : ∀ j, |f j| ≤ B) : |contract f| ≤ 4*B := by
    unfold contract
    refine (abs_add_le ..).trans ?_
    linarith only [abs_add_le (f O+f X) (f Y),abs_add_le (f O) (f X),hf O,hf X,hf Y,hf Axis.B]
  rw [acceleration,abs_neg,show 48*b.G^2 = 4*(4*(3*b.G*b.G)) by ring]
  apply sum
  intro j
  apply sum
  intro k
  rw [abs_mul,abs_mul]
  have := hb.1
  gcongr
  · exact connection ha ht θ _ _ _
  · exact aux _
  · exact aux _

def transverse (u : ℝ → Velocity) (t : ℝ) := (u t).b/(u t).G

theorem slow (h : Geodesic o γ u) (ht : 0 ≤ t) : |transverse u t| ≤ 1 := by
  rw [transverse,abs_div,abs_of_pos (h.unit _ ht).1,div_le_one (h.unit _ ht).1]
  exact (Velocity.spatial (h.unit _ ht)).2.2.2.le

theorem speed (ha : Tail o C) (h : Geodesic o γ u) (ht : 0 ≤ t) :
    ∃ d, HasDerivAt (transverse u) d t ∧ |d| ≤ 96 := by
  let r := (pose o t (γ t)).rates
  let A (i) := acceleration r (u t) i
  let g := (u t).G
  have hg : 0 < g := (h.unit _ ht).1
  have b (i) : |A i/g/g| ≤ 48 := by
    rw [abs_div,abs_div,abs_of_pos hg,div_le_iff₀ hg,div_le_iff₀ hg,mul_assoc,← sq]
    exact boost_bound ha (h.zero.le.trans ht) _ (h.unit _ ht) i
  refine ⟨A B/g/g-transverse u t*(A O/g/g),?_,?_⟩
  · convert! (h.law _ ht B).div (h.law _ ht O) hg.ne' using 1
    change A B/g/g-((u t).b/g)*(A O/g/g) = (A B/g*g-(u t).b*(A O/g))/g^2
    field_simp
  exact (abs_sub ..).trans (by
    rw [abs_mul]
    linarith only [b B,mul_le_mul (slow h ht) (b O) (abs_nonneg _) zero_le_one])

end
end Tidal.MotionPeak
