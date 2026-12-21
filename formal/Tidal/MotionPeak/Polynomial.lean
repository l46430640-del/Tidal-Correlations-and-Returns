import Tidal.MotionPeak.Tilt

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

open Tides
variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C δ B : ℝ}
    {t θ v d : ι → ℝ} {r : ι → Polar} {x : Core s.K} {n H D P L h z b u w : s.K}

open Sharp Summits
variable {k f g l l₀ m m₀ q q₀ : ι → ℝ} {X Y Z : s.K}

def ratio (A B D h z : ℝ) :=
  -Rigidity.realPart A B D h z / |z*Rigidity.slopePart A B D h z|

theorem cancel (o : Orbit) {t : ℝ} (ht : o.a ≤ t) (θ : ℝ) :
    Passage.quotient (Rigidity.scalar o (t,θ)) =
      ratio (Rigidity.a₀ o t) (Rigidity.a₁ o t) (Rigidity.a₂ o t)
        (pose o t θ).h |(pose o t θ).ζ| := by
  have hc : 0 < Rigidity.coeff o (t,θ) := by
    rw [Rigidity.coeff_eq ht]
    have := lapse_pos ht θ
    dsimp only
    positivity
  have h4 (z : ℝ) : |z|^4 = z^4 := by rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,sq_abs]
  rw [Passage.quotient,Rigidity.scalar_eq ht]
  simp only [Rigidity.even,Rigidity.odd,Rigidity.h,Rigidity.z,ratio,Rigidity.realPart,
    Rigidity.slopePart,pose,sq_abs,h4,abs_mul,abs_abs,abs_of_pos hc,← mul_neg]
  rw [← mul_assoc (Rigidity.coeff _ _),mul_assoc (Rigidity.coeff _ _),
    mul_div_mul_left _ _ hc.ne']

theorem polynomial (A : Near s k l l₀ X) (B : Near s k m m₀ Y) (D : Near s k q q₀ Z)
    (U : Near s k f (fun _ => 0) 0) (V : Near s k g (fun _ => 1) 1) (hy : Y ≠ 0) :
    Near s k (fun i => ratio (l i) (m i) (q i) (f i) (g i))
      (fun i => (l₀ i-q₀ i)/|m₀ i|) ((X-Z)/|Y|) := by
  let N := Near.fixed k (Read.zero s)
  let L := Near.fixed k (Read.two s)
  let M := Near.fixed k (Read.ofNat s 3)
  let K := Near.fixed k (Read.four s)
  let R := Near.fixed k (Read.ofNat s 6)
  have W := U.sq.sub V.sq
  have Hr := N.sub (((A.mul W).add ((B.mul U).mul (U.sq.sub (M.mul V.sq)))).add
    (D.mul ((U.sq.sq.sub (((R.mul U.sq).mul V.sq))).add V.sq.sq)))
  have Hi := (V.mul ((((L.mul A).mul U).add (B.mul ((M.mul U.sq).sub V.sq))).add
    (((K.mul D).mul U).mul W))).absolute
  simp [neg_add_eq_sub] at Hr Hi
  have hh := Hr.div Hi (abs_ne_zero.mpr hy)
  simpa [ratio,Rigidity.realPart,Rigidity.slopePart,neg_add_eq_sub,
    show ∀ x : ℝ, x^4=(x^2)^2 from fun x => pow_mul x 2 2] using! hh

end
end Tidal.MotionPeak
