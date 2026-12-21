import Tidal.HorizonGap.Short

open Set Filter Topology Metric MeasureTheory
namespace Tidal.HorizonGap
noncomputable section
open scoped NNReal

open Real Turn Homogeneous Quadrature Landing Reduced Horizon LongWave
open scoped ENNReal
variable {o : Orbit} {g G : World} {A B C P L κ c θ F t s u x a b δ α β : ℝ}
  {R V : ℝ → ℝ}

def lightLeft (g : World) (t : ℝ) := ∫ u in Ioi t, rays g u

theorem finite (e : Entry o a b C) (hw : Radial o κ c θ L G) :
    IntegrableOn (rays G) (Ioi (clock o κ o.a)) := by
  let A := clock o κ o.a
  have hi := (integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ)/2 < 0) A).const_mul
    (exp (-A/2)/b)
  apply Integrable.mono' hi (rays_cont hw.toSolution).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs,abs_of_pos (show 0 < rays G t from AreaWave.a_pos ..)]
  apply le_trans (e.speed hw (mem_Ioi.mp ht).le)
  change exp (-(t+A)/2)/b ≤ exp (-A/2)/b*exp (-1/2*t)
  rw [div_mul_eq_mul_div,← exp_add,show -A/2+-1/2*t = -(t+A)/2 by ring]

theorem dominated (hw : Solution P g) (hi : IntegrableOn (rays G) (Ioi A))
    (hv : ∀ t > A, rays g t ≤ rays G t) : IntegrableOn (rays g) (Ioi A) := by
  apply Integrable.mono' hi (rays_cont hw).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_eq_abs,abs_of_pos (show 0 < rays g t from AreaWave.a_pos ..)]
  exact hv t ht

theorem radius (hw : Solution P g) (hi : IntegrableOn (rays g) (Ioi A)) :
    ∃ R, Remaining R (rays g) ∧ ∀ t ≥ A, R t = lightLeft g t :=
  ⟨_,remaining (rays_cont hw) (fun _ => AreaWave.a_pos ..) hi,fun _ => residual hi⟩

theorem positive_gap (h : Twin o κ P g) (hw : Radial o κ c θ L G)
    (hi : IntegrableOn (rays G) (Ioi (clock o κ o.a))) (ht : clock o κ o.a ≤ t) :
    lightLeft g t < lightLeft G t := by
  obtain ⟨R,hr,hr'⟩ := radius hw.toSolution hi
  obtain ⟨V,hv,hv'⟩ := radius h.toSolution
    (dominated h.toSolution hi fun _ hu => (h.faster hw hu).le)
  rw [← hv' t ht,← hr' t ht]
  exact h.longer hw hr hv ht

theorem late (e : Entry o a b C) (hw : Radial o κ c θ L G)
    (hr : Remaining R (rays G)) (ht : clock o κ o.a ≤ t) :
    R t ≤ 2*upper (clock o κ o.a) b t := by
  have hu := upper_left e.density (clock o κ o.a)
  have he := ge_of_tendsto (hr.limit.sub hu.limit)
    ((eventually_ge_atTop t).mono (fun s hs =>
      show R t-2*upper (clock o κ o.a) b t ≤ R s-2*upper (clock o κ o.a) b s by
        have hd := deriv_compare (f := fun v => 2*upper (clock o κ o.a) b v) (g := R) hs
          fun v hv => ⟨_,_,hu.deriv v,hr.deriv v,neg_le_neg (e.speed hw (ht.trans hv.1))⟩
        linarith))
  linarith

end
end Tidal.HorizonGap
