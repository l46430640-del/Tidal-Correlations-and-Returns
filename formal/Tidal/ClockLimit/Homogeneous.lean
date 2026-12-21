import Tidal.ClockLimit.Expansion
import Tidal.Homogeneous.Branch

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open Focus

theorem finite (s : Model) (d : Bool) (b : Launch) :
    Tendsto (elapsed s d b) atTop (𝓝 (lifetime s d b)) ∧
      ∀ t ≥ s.A, elapsed s d b t < lifetime s d b := by
  obtain ⟨z,_,hk,hm⟩ := minimum s s.A
  obtain ⟨_,_,hc⟩ := collar s s.A hk
  obtain ⟨x,r,w,hw⟩ := watched s d b le_rfl
  exact (Watch.lifetime (increasing s d b) hw hc hk hm).imp_right And.left

/-- Finiteness of one normal clock suffices when the lapse is spatially constant. -/
theorem homogeneous (h : Homogeneous.Uniform s.P s.g) : Focuses s := by
  intro k hk
  by_contra! hn
  have hu (t x : ℝ) : s.N (t,x) = s.N (t,0) := by
    simp only [Model.N,Model.V,Model.D,Model.R,World.twist,AreaWave.b,h.sheet,h.uniformF]
  have hg (t : ℝ) (ht : s.A ≤ t) : 3/4 ≤ k*s.N (t,0) := by
    obtain ⟨x,_,hx⟩ := hn t ht
    rw [Model.theta,div_le_iff₀ (s.Npos _),s.sum_reading,hu] at hx
    exact (Endpoint.bound _).trans hx
  have hv := (finite s false (0 : Launch)).2
  let f := Replica.elapsed s 0
  let L := lifetime s false 0
  have hL (u : ℝ) (ht : s.A ≤ u) : f u < L := hv u ht
  let B := s.A+1+4/3*k*(L-f s.A)
  have hb : s.A ≤ B := (le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (hL _ le_rfl).le)))
  have hc := Turn.deriv_compare (f := fun u => u*(3/4)) (g := fun u => k*f u) hb
    (fun t ht => ⟨_,_,(hasDerivAt_id' t).mul_const _,(Replica.delapsed s 0 t).const_mul _,
      by simpa only [one_mul] using hg t ht.1⟩)
  have hd := mul_lt_mul_of_pos_left (hL B hb) hk
  unfold B at hc hd
  linarith only [hc,hd]

end
end Tidal.ClockLimit
