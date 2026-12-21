import Tidal.Still.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Still
noncomputable section
open scoped NNReal

open Real Turn Particle Particle.Sky Liouville Uniqueness
open scoped Classical
variable {o : Orbit} {a : Mark} {p r : ℝ → Plane} {q : Plane}
  {t u v x y s d z K U : ℝ}
theorem close (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (ht : 0 ≤ t) (hl : width o t ≤ 1) (hu : t ≤ u)
    (hv : ∀ w ∈ Icc t u, |vertical o p w| ≤ 4*(o.R w/o.h w)) :
    |p t 0-p u 0| ≤ 256*width o t := by
  have hx := hp.zero.le.trans ht
  have hy := hx.trans hu
  linarith only [reach hp hm hk ht hl hu hv,(bounds hx).2,(bounds hy).1,positive hy]

theorem finite_close (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : p u 1 = 0) (ht : 0 ≤ t) (hl : width o t ≤ 1) (hu : t ≤ u) :
    |p t 0-p u 0| ≤ 256*width o t :=
  close hp hm hk ht hl hu fun _ hw => finite hp hm hk hz (ht.trans hw.1) hw.2

theorem rest (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hp' : Tendsto p atTop (𝓝 q)) (hz : q 1 = 0) (ht : 0 ≤ t) :
    |vertical o p t| ≤ 4*(o.R t/o.h t) :=
  transverse hp hm hk (hz ▸ tendsto_pi_nhds.mp hp' 1) ht

theorem angle (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hp' : Tendsto p atTop (𝓝 q)) (hz : q 1 = 0) (ht : 0 ≤ t) (hl : width o t ≤ 1) :
    |p t 0-q 0| ≤ 256*width o t := by
  apply le_of_tendsto (((tendsto_pi_nhds.mp hp' 0).const_sub (p t 0)).abs)
  filter_upwards [eventually_ge_atTop t] with u hu
  exact close hp hm hk ht hl hu fun _ hw => rest hp hm hk hp' hz (ht.trans hw.1)

theorem converges (hp : Flight o a p) (hm : a.m = 0) (hk : a.k = 0)
    (hz : Tendsto (fun t => p t 1) atTop (𝓝 0)) :
    ∃ z : ℝ, Tendsto p atTop (𝓝 ![z,0]) := by
  obtain ⟨s,hs,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and (late o)).exists
  have ht := hp.zero.le.trans hs
  have he : Tendsto (fun t => 32*allowance o (max s t)) atTop (𝓝 0) := by
    have h := (vanishes o).const_mul 256
    rw [mul_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact .of_forall fun t => by
        have hx := ht.trans (le_max_left s t)
        linarith only [(bounds hx).1,positive hx]
    filter_upwards [eventually_ge_atTop s] with t hu
    rw [max_eq_right hu]
    linarith only [(bounds (ht.trans hu)).2]
  obtain ⟨z,hz',_⟩ := convergence (f := fun t => p (max s t) 0) he fun t _ u hu =>
    reach hp hm hk (hs.trans (le_max_left ..)) ((thinner ht (le_max_left ..)).trans hl)
      (max_le_max_left _ hu) fun _ hw =>
        transverse hp hm hk hz (hs.trans ((le_max_left ..).trans hw.1))
  refine ⟨z,tendsto_pi_nhds.mpr ?_⟩
  intro i
  fin_cases i
  · exact hz'.congr' ((eventually_ge_atTop s).mono fun _ hu => by simp [max_eq_right hu])
  exact hz

end
end Tidal.Still
