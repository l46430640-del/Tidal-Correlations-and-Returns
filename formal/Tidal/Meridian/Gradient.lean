import Tidal.Meridian.Wave

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Meridian
noncomputable section
open scoped NNReal

open Real Weighted Tidal.Frame Turn
open scoped ContDiff ENat
variable {s θ κ x w t ν φ n P C J U E : ℝ} {o : Orbit} {k : ℕ}
open AreaWave Amplify
variable {r d : Polar} {l : ℝ}
variable {u B : ℝ} {i : Fin 6}
open Landing

theorem cost_pos' (ht : o.a ≤ t) :
    0 ≤ Exposure.cost o t := zero_le_one.trans (Exposure.one_le ht)

theorem gradient (ht : o.a ≤ t) (hB : 1 ≤ B) (hb : exp (logSpeed o κ t)/step κ (o.s t) ≤
    B*(1+Exposure.shear o t)) (hC : 2*cost (k+1)*B ≤ C)
    (hw : |w| ≤ step κ (o.s t)) (θ x : ℝ) (i : Fin 6) :
    Control w k x (fun y => vel (arc o κ θ t) i x*deriv (col (arc o κ θ t) i) y)
      (C*Exposure.cost o t) := by
  have hu := cost_pos (k+1)
  have hc := (show 0 ≤ 2*cost (k+1)*B by positivity).trans hC
  by_cases hi : 2 ≤ i
  · have hh : 0 < step κ (o.s t) := exp_pos _
    have hv : |vel (arc o κ θ t) i x| ≤ exp (logSpeed o κ t) :=
      speed_size (arc o κ θ t) x i
    have he := (div_le_div_of_nonneg_right hv hh.le).trans hb
    have hg := (wave ht κ θ x (k+1) hi).derivative hh
    have h₀ := (hg.resize hh hw).scale (vel (arc o κ θ t) i x)
    have ha : Input B (Exposure.size o t) (Exposure.twistSq o t) (Exposure.shear o t) 0 :=
      ⟨hB,Exposure.nonneg ht,(Exposure.twist_pos ht).le,Exposure.shear_nonneg ht,le_rfl,zero_le_one⟩
    apply h₀.mono
    calc
      _ = |vel (arc o κ θ t) i x|/step κ (o.s t)*(2*cost (k+1)*Exposure.size o t) := by ring
      _ ≤ B*(1+Exposure.shear o t)*(2*cost (k+1)*Exposure.size o t) :=
        mul_le_mul_of_nonneg_right he (wave ht κ θ x (k+1) hi).nonneg
      _ = 2*cost (k+1)*B*(Exposure.size o t*(1+Exposure.shear o t)) := by ring
      _ ≤ _ := mul_le_mul hC ha.grad_le (mul_nonneg ha.waves (by have := ha.gradient; positivity)) hc
  have he : vel (arc o κ θ t) i x = 0 := by
    fin_cases i <;> first | rfl | contradiction
  simp only [he,zero_mul]
  exact (Control.const _).mono (by rw [abs_zero]; exact mul_nonneg hc (cost_pos' ht))

theorem late (hu : u ∈ Icc o.a t) (ha : o.shift ≤ clock o κ t) :
    |Barrier.scale (clock o κ t)| ≤ step κ (o.s u) := by
  rw [Barrier.scale,abs_of_pos (exp_pos _),step,exp_le_exp]
  have he := o.age_le hu.1
  unfold Orbit.age at he
  unfold clock at *
  linarith only [ha,he,o.T_le hu.1 hu.2]

theorem reference (ho : Exposure.Regular o) (κ : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ≥ o.a, o.shift ≤ clock o κ t → ∀ θ,
      Evolve.Reference o (sheet o κ θ) k C κ t := by
  obtain ⟨B,hB,hb⟩ := light_bounds ho κ
  let C := max B (max (2*cost k) (2*cost (k+1)*B))
  have hC : B ≤ C := le_max_left _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max (2*cost k) (2*cost (k+1)*B) ≤ C from le_max_right _ _)
  refine ⟨C,hB.trans hC,fun t ht ha θ s hs x => ?_⟩
  have hu := Barrier.range ht hs
  have hw := late hu ha
  obtain ⟨hc,hg⟩ := hb _ hu.1
  let u := Barrier.time o s
  change Background _ _ _ _ _ _ _ (arc o κ θ u)
  refine ⟨fun i hi y => ?_,hc.trans hC,?_,fun i hi => ?_,gradient hu.1 hB hg h₂ hw θ x⟩
  · fin_cases i <;> first | rfl | contradiction
  · rw [arc,density (o.npos hu.1) (sqrt_pos.mpr (o.φpos hu.1))]
    simp only [pose,sq_sqrt (o.φpos hu.1).le,Exposure.twistSq,u]
    have hn := o.npos hu.1
    exact div_le_div_of_nonneg_left (o.φpos hu.1).le (by positivity) (by nlinarith [sq_nonneg (o.n u)])
  · exact ((wave hu.1 κ θ x k hi).resize (exp_pos _) hw).mono
      (mul_le_mul_of_nonneg_right h₁ (Exposure.nonneg hu.1))

end
end Tidal.Meridian
