import Tidal.SliceRank.Triple

open Set Filter Topology Metric MeasureTheory
namespace Tidal.SliceRank
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Rigidity
open scoped Classical ComplexConjugate
variable {H n p W J E t θ s x y : ℝ} {z : ℂ} {o : Orbit}

theorem fields (ht : o.a ≤ t) :
    HasDerivAt o.n (o.e t/2-2*o.n t*(o.h t-o.n t)) t ∧
    HasDerivAt o.p (-wall o t*o.j t) t ∧
    HasDerivAt o.j (wall o t*o.p t-o.n t*o.j t) t ∧
    HasDerivAt (wall o) (o.j t*o.p t-o.n t*wall o t) t := by
  have h := o.flow t ht
  refine ⟨?_,?_,?_,?_⟩
  · convert h.hn using 1
    linarith only [o.constraint ht]
  · convert h.hp using 1
    simp only [wall,Orbit.j]; ring
  · convert! h.hR.mul h.hs.sinh using 1
    simp only [wall,Orbit.j]; ring
  convert! h.hR.mul h.hs.cosh using 1
  simp only [wall,Orbit.j]; ring

theorem rates (ht : o.a ≤ t) :
    HasDerivAt (a₀ o) (dA (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)) t ∧
    HasDerivAt (a₁ o) (dB (o.h t) (o.n t) (o.p t) (wall o t) (o.j t) (o.e t)) t ∧
    HasDerivAt (a₂ o) (dC (o.n t) (o.j t) (o.e t)) t := by
  obtain ⟨hn,hp,hJ,hW⟩ := fields ht
  have hh := o.dh ht
  have hE := o.de ht
  refine ⟨?_,?_,?_⟩
  · convert! ((((((hh.pow 2).add (hW.pow 2)).const_mul 4).mul hE).sub (hE.pow 2)).sub
      (((hn.const_mul 4).mul hJ).mul ((hh.mul hJ).add (hW.mul hp)))) using 1
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,dA,Orbit.e]
    ring
  · convert! (((((hh.mul hE).sub (hn.mul (hJ.pow 2))).mul hp).add
      ((hW.mul hJ).mul hE)).const_mul (-6)) using 1
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,dB,Orbit.e]
    ring
  convert! (hE.pow 2).const_mul 3 using 1
  simp only [dC]
  ring

end
end Tidal.SliceRank
