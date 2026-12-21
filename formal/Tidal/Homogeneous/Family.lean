import Tidal.Homogeneous.Kasner
import Tidal.Homogeneous.Seed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Homogeneous
noncomputable section
open scoped NNReal

open Real Quadrature AreaWave Evolve Amplify
open scoped ContDiff ENat
variable {g G : World} {P t s x y A B C α β q : ℝ} {p : Weaver.Point}

theorem example_of_ratio (hp : 0 < P) (hq : 1 < q) (A f Q : ℝ) :
    ∃ g, Branch P g ∧ g.f (A,0) = f ∧ g.q (A,0) = Q ∧
      Roots g (q^2) 1 ∧ parameter g 1 = q := by
  have hq' := one_pos.trans hq
  let D := 4*(q-1)^2/q
  have hd : 0 < D := div_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hq))) hq'
  obtain ⟨g,hg,hn,hv,ht,hf,hQ⟩ := start hp hq' two_pos A (log D/2) f Q
  have he : 2*strength g A = D := by
    rw [← charge,ht,mul_div_cancel₀ _ two_ne_zero,exp_log hd]
  have hh : energy g A = q^2+1 := by
    rw [energy,hn,hv,he]
    unfold D
    field_simp; ring
  have hu : momentum g A = 2*q := by rw [momentum,hn,hv,mul_comm]
  refine ⟨g,hg,hf,hQ,⟨one_pos,by nlinarith,fun t => ?_,fun t => ?_⟩,?_⟩
  · rw [hg.H_eq t A,hh]
  · rw [hg.p_eq t A,hu]; ring
  rw [parameter,hg.p_eq 0 A,hu]; ring

theorem simple (h : Branch P g) (r : Roots g α β) :
    0 < β ∧ 1 < parameter g β ∧
    (∀ t, density g t ∈ Ioo β α) ∧
    (∀ t x, a g.v (t,x) ≤ β⁻¹*exp (-t)) ∧
    (∀ t, 0 < momentum g t ∧ energy g t = α+β) :=
  ⟨r.positive,(shape h r).1,r.between,h.light r,fun t => ⟨h.p_pos t,(r.sum _).symm⟩⟩

end
end Tidal.Homogeneous
