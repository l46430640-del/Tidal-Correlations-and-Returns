import Tidal.Exposure.Pointwise

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Exposure
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse Landing
variable {o : Orbit} {a : Train} {s t u v A C r κ : ℝ} {i : ℕ}
  {j : ℕ → ℕ} {x y : ℕ → ℝ}
variable {K ν q : ℝ} {m : ℕ}

def action (o : Orbit) := Tidal.Frame.primitive o.a (fun u => o.n u * cost o u)

theorem daction (ht : o.a ≤ t) : HasDerivAt (action o) (o.n t * cost o t) t := by
  apply Tidal.Frame.primitive_deriv _ ht
  intro u hu
  have hn := (o.npos hu).ne'
  have hc := (o.flow _ hu).hn.continuousAt
  have he := (o.de hu).continuousAt
  have hp := (o.flow _ hu).hφ.continuousAt
  have hj : ContinuousAt o.j u :=
    (o.flow _ hu).hR.continuousAt.mul (o.flow _ hu).hs.sinh.continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold cost coeff size twistSq shear
  fun_prop (disch := first | exact hn | exact pow_ne_zero 2 hn)

theorem Strip.integrated (h : Strip o κ K t) :
    action o t - action o o.a ≤ 24 * Landing.clock o κ t := by
  have he := deriv_compare (f := action o) (g := fun u => 2*charge o K u) h.active
    fun u hu => ⟨_,_,daction hu.1,(dcharge hu.1 K).const_mul 2,h.controls_cost hu⟩
  linarith only [he,h.total]

theorem Strip.integral (h : Strip o κ K t) :
    (∫ u in o.a..t, o.n u * cost o u) ≤ 24 * Landing.clock o κ t := by
  have he := h.integrated
  simp only [action,Tidal.Frame.primitive,intervalIntegral.integral_same,sub_zero] at he
  apply le_trans _ he
  apply le_of_eq
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le h.active] at hu
  simp only [max_eq_right hu.1]

theorem from_tail (hc : ∀ t, a.z 0 ≤ t → Flux.Rough C (State.chart a.o t)) :
    Regular a.o := ⟨C,eventually_atTop.2 ⟨_,hc⟩⟩

theorem regular (h : Generic.Survey o C) : Regular o := by
  obtain ⟨a,_,rfl,_,_,hr⟩ := Landing.visits h (by norm_num : (0:ℝ) < 1/8) (by norm_num)
  exact from_tail hr

theorem choose (h : Generic.Survey o C) (hm : 4 ≤ m) (he : Even m)
    (hq : 1 < q) (hv : ν ≠ 0) (κ : ℝ) :
    ∃ Y σ s, Chosen o κ ν m q Y σ s ∧ Tendsto Y atTop atTop ∧
      ∀ᶠ i in atTop, Strip o κ (limit o (Y i)) (Y i) := by
  obtain ⟨a,j,_,Y,s,rfl,ha,hj,ho,hp,hs⟩ := Landing.choose h hm he hq hv κ
  have ht := hp.mono fun _ hi => hi.last
  exact ⟨Y,_,s,hs,tendsto_atTop_mono' _ (ht.mono fun _ hu => hu.mem.1)
    ((Orbit.sequence_atTop a.chain).comp ha.top),bounded ha hj (from_tail ho) ht⟩

end
end Tidal.Exposure
