import Tidal.Uniqueness.Speed

open Set Filter Topology Real
namespace Tidal.Uniqueness
noncomputable section
open Turn Tidal.Frame Particle Particle.Sky Liouville Tidal.Data
open scoped Classical

/-! Strip off the square root before using smooth dependence.
The regular entries have a common Lipschitz constant even at the poles. -/

variable {o : Orbit} {C t : ℝ} {a : Mark} {p r : ℝ → Plane} {q : Plane}

abbrev Coeff := Fin 6 → ℝ

def coeff (o : Orbit) (t : ℝ) : Coeff :=
  ![o.R t,(back o t).C,o.j t,o.p t,o.h t,o.φ t]

def parts (a : Mark) (z : Coeff × Plane) : Fin 3 → ℝ :=
  let b := z.1
  let x := z.2 0
  let ρ := z.2 1
  let f := b 1-b 2*cos x
  let l := a.k-(a.c+2*b 4-b 3*cos x)*a.m
  ![l,b 5*((b 0/2+a.m^2*f)*b 2*sin x-l*a.m*b 3*sin x),
    ρ^2+b 5*(b 0*f+(a.m*f)^2+l^2)]

theorem smooth (a : Mark) : ContDiff ℝ 1 (parts a) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> norm_num [parts] <;> fun_prop

theorem unpack (ht : o.a ≤ t) (a : Mark) (p : Plane) :
    parts a (coeff o t,p) = ![(back o t).L a (p 0),(back o t).slope a (p 0),
      (back o t).W a (p 0) (p 1)^2] := by
  rw [W_sq _ _ _ (back_good ht)]
  simp only [Sky.slope,mass,F_eq]
  rfl

theorem coeff_zero (h : Tail o C) : Tendsto (coeff o) atTop (𝓝 0) := by
  have hh := vanishes_h h
  have hr := vanishes_R o
  have hc : Tendsto (fun t => (back o t).C) atTop (𝓝 0) := by
    have he := hr.add hh
    rw [add_zero] at he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      ((eventually_ge_atTop o.a).mono fun _ ht => (C_pos (back_good ht)).le)
      ((eventually_ge_atTop o.a).mono fun _ ht => C_upper ht)
  have hi (f : ℝ → ℝ) (hf : ∀ t, o.a ≤ t → |f t| ≤ o.h t) : Tendsto f atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
        (.of_forall fun _ => abs_nonneg _) ((eventually_ge_atTop o.a).mono hf))
  have hφ := hh.pow 2
  rw [show (0:ℝ)^2 = 0 by norm_num] at hφ
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hr
  · exact hc
  · exact hi _ fun _ ht => (o.j_lt ht).le
  · exact hi _ fun _ ht => (o.p_lt ht).le
  · exact hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφ
    ((eventually_ge_atTop o.a).mono fun _ ht => (o.φpos ht).le)
    ((eventually_ge_atTop o.a).mono fun _ ht => (sqrt_le_iff.mp (phi_le ht)).2)

def span (p r : Plane) := |p 0-r 0|+|p 1-r 1|

theorem span_pos (p r : Plane) : 0 ≤ span p r := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem diff (h : Tail o C) (hp : Arrives o a p q) (hr : Arrives o a r q) :
    ∃ D ≥ (1:ℝ), ∀ᶠ t in atTop,
      |(back o t).L a (p t 0)-(back o t).L a (r t 0)| ≤ D*span (p t) (r t) ∧
      |(back o t).slope a (p t 0)-(back o t).slope a (r t 0)| ≤ D*span (p t) (r t) ∧
      |packet o a p t^2-packet o a r t^2| ≤ D*span (p t) (r t) := by
  obtain ⟨K,S,hs,hk⟩ := (smooth a).locallyLipschitz (0,q)
  refine ⟨max 1 K,le_max_left ..,?_⟩
  have hh := coeff_zero h
  filter_upwards [eventually_ge_atTop o.a,(hh.prodMk_nhds hp.tends).eventually hs,
    (hh.prodMk_nhds hr.tends).eventually hs] with t ht h1 h2
  have hd : dist (coeff o t,p t) (coeff o t,r t) ≤ span (p t) (r t) := by
    rw [Prod.dist_eq,dist_self,max_le_iff,dist_pi_le_iff (span_pos ..)]
    refine ⟨span_pos ..,fun i => ?_⟩
    rw [Real.dist_eq]
    unfold span
    fin_cases i
    · exact le_add_of_nonneg_right (abs_nonneg _)
    exact le_add_of_nonneg_left (abs_nonneg _)
  have he (i : Fin 3) := (dist_le_pi_dist _ _ i).trans ((hk.dist_le_mul _ h1 _ h2).trans
    (mul_le_mul (le_max_right (1:ℝ) (K:ℝ)) hd dist_nonneg (zero_le_one.trans (le_max_left ..))))
  simp only [unpack ht,Real.dist_eq] at he
  exact ⟨he 0,he 1,he 2⟩

end
end Tidal.Uniqueness
