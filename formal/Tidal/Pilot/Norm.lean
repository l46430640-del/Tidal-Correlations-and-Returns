import Tidal.Pilot.Flight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Pilot
noncomputable section
open scoped NNReal

open Real Weaver Quadrature
variable {h : Form} {p : Point} {ρ : ℝ}

/-- The mass shell projects the spatial derivatives onto a unit vector.
This estimate keeps the Euclidean length of all four derivatives. -/
theorem Form.project (hl : 0 < h.l p) (ρ : ℝ) :
    |h.slope p ρ| ≤ √((ang h.l p)^2+(ang h.m p)^2+(ang h.k p)^2+(ang h.speed p*ρ)^2) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (![h.l p,h.m p,h.k p,h.speed p*ρ] : Fin 4 → ℝ)
    (![ang h.l p,ang h.m p,ang h.k p,ang h.speed p*ρ] : Fin 4 → ℝ)
  simp only [Fin.sum_univ_four] at hc
  rw [le_sqrt (abs_nonneg _) (by positivity),sq_abs,slope,div_pow,
    div_le_iff₀ (sq_pos_of_pos (ham_pos hl ρ)),mul_comm _ (h.ham p ρ^2),sq hl,square]
  exact hc

theorem Form.geobound (hl : 0 < h.l p) (ρ : ℝ) :
    |h.force p ρ| ≤ √((ang h.l p)^2+(ang h.m p)^2+(ang h.k p)^2+(ang h.speed p*ρ)^2)
      + |h.push p| := by
  rw [force]
  apply (abs_sub ..).trans
  rw [abs_neg]
  exact add_le_add_left (project hl ρ) _

theorem Form.euclidean (hl : 0 < h.l p) (ρ : ℝ) :
    |h.force p ρ| ≤ √((ang h.l p)^2+(ang h.m p)^2+(ang h.k p)^2) +
      |ang h.speed p| * |ρ| + |h.push p| := by
  apply (geobound hl ρ).trans
  rw [← abs_mul]
  apply add_le_add_left
  rw [sqrt_le_iff,add_sq,sq_sqrt (by positivity),sq_abs]
  exact ⟨by positivity,add_le_add_left (le_add_of_nonneg_right (by positivity)) _⟩

theorem Flight.geobound {P t : ℝ} {g : World} {m : Charge} {γ : ℝ → Plane}
    (hd : Flight (metric g m) γ t) (hs : Solution P g) (hm : 0 < m.twist) :
    let h := metric g m
    let p : Point := (t,γ t 0)
    |deriv (fun u => γ u 1) t| ≤
      √((ang h.l p)^2+(ang h.m p)^2+(ang h.k p)^2+(ang h.speed p)^2*(γ t 1)^2) +
      g.density p*exp (g.twist p)^2/m.twist*|shifted g m p| := by
  intro h p
  rw [hd.dmomentum.deriv]
  refine (Form.geobound ((valid hs hm).positive p) _).trans_eq ?_
  have hh : 0 < g.density p*exp (2*g.twist p)/m.twist :=
    div_pos (mul_pos (exp_pos _) (exp_pos _)) hm
  rw [mul_pow,show (metric g m).push p = g.density p*exp (2*g.twist p)/m.twist*shifted g m p
    from rfl,abs_mul,abs_of_pos hh,two_mul,exp_add,← sq]

end
end Tidal.Pilot
