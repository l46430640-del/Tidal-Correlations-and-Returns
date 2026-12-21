import Tidal.Pilot.Shape

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
open scoped ContDiff ENat
variable {A B P t s x ρ r C κ c θ : ℝ} {p : Point} {g : World} {F G : Scalar}
namespace Form
variable {h : Form} (hv : Valid P h)
include hv

theorem position (p : Point) (ρ : ℝ) :
    Along p AreaWave.X (fun q => h.ham q ρ) (h.slope p ρ) := by
  have hh := square_pos (hv.positive p) ρ
  have he : Along p AreaWave.X (fun q => h.square q ρ) _ :=
    ((((AreaWave.value hv.l.smooth.contDiffAt).sq.add
      (AreaWave.value hv.m.smooth.contDiffAt).sq).add
      (AreaWave.value hv.k.smooth.contDiffAt).sq).add
      (((AreaWave.value hv.speed.smooth.contDiffAt).mul (Along.const _ _ ρ)).sq))
  apply (he.sqrt hh).eq
  unfold slope ham ang AreaWave.X
  ring

theorem momentum (p : Point) (ρ : ℝ) : HasDerivAt (h.ham p) (h.angle p ρ) ρ := by
  have he := (((hasDerivAt_id' ρ).const_mul (h.speed p)).pow 2).const_add
    (h.l p^2+h.m p^2+h.k p^2)
  have hx : 0 < h.l p := hv.positive p
  apply (he.sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv
  simp only [angle,ham,square,Pi.pow_apply]
  ring

theorem smooth_ham : ContDiff ℝ ∞ (fun p : Point × ℝ => h.ham p.1 p.2) := by
  have he {F : Scalar} (hf : Smooth P F) :
      ContDiff ℝ ∞ (fun p : Point × ℝ => F p.1) := hf.smooth.comp contDiff_fst
  have hs : ContDiff ℝ ∞ (fun p : Point × ℝ => h.square p.1 p.2) :=
    ((((he hv.l).pow 2).add ((he hv.m).pow 2)).add ((he hv.k).pow 2)).add
      (((he hv.speed).mul contDiff_snd).pow 2)
  exact hs.sqrt (fun p => (square_pos (hv.positive _) _).ne')

theorem angular_deriv (t x ρ : ℝ) :
    HasDerivAt (fun y => h.ham (t,y) ρ) (h.slope (t,x) ρ) x := by
  have he : ContDiff ℝ ∞ (fun q => h.ham q ρ) :=
    (smooth_ham hv).comp (contDiff_id.prodMk contDiff_const)
  exact AreaWave.at_angle he.contDiffAt (position hv (t,x) _)

theorem smooth_flow : ContDiff ℝ ∞ (fun p : ℝ × Plane => h.drive p.1 p.2) := by
  let loc (p : ℝ × Plane) : Point := (p.1,p.2 0)
  have ht : ContDiff ℝ ∞ loc := by unfold loc; fun_prop
  have hp : ContDiff ℝ ∞ (fun p : ℝ × Plane => h.ham (loc p) (p.2 1)) :=
    (smooth_ham hv).comp (ht.prodMk (by fun_prop))
  have hz (p : ℝ × Plane) : h.ham (loc p) (p.2 1) ≠ 0 := (ham_pos (hv.positive _) _).ne'
  have he {F : Scalar} (hf : Smooth P F) := hf.smooth.comp ht
  have hx {F : Scalar} (hf : Smooth P F) :
      ContDiff ℝ ∞ (fun p => ang F (loc p)) := (Evolve.diff_smooth hf.smooth _).comp ht
  apply contDiff_pi.mpr; intro i
  fin_cases i
  · exact (he hv.speed).mul (((he hv.speed).mul (by fun_prop)).div hp hz)
  · exact ((((((he hv.l).mul (hx hv.l)).add ((he hv.m).mul (hx hv.m))).add
      ((he hv.k).mul (hx hv.k))).add (((he hv.speed).mul (by fun_prop)).mul
      ((hx hv.speed).mul (by fun_prop)))).div hp hz).neg.sub (he hv.push)

end Form

end
end Tidal.Pilot
