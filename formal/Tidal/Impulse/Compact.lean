import Tidal.Impulse.Action

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Impulse
noncomputable section
open scoped NNReal

open Real Turn Pilot Weighted Evolve
open scoped ContDiff ENat
variable {o : Orbit} {m : Charge} {g : Quadrature.World} {p d : Collar.Piece}
  {a b r x t u T E H S M A B P κ c θ ρ : ℝ} {k : ℕ} {f : ℝ → ℝ}
open Landing
variable {γ : ℝ → Plane} {s : ℝ}

def payload (o : Orbit) (κ : ℝ) (γ : ℝ → Plane) (t : ℝ) := γ (clock o κ t) 1

theorem change (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (ha : o.a ≤ s) (hs : s ≤ t)
    (hd : Flight (metric g m) γ (clock o κ t))
    (hx : Slip g o κ c θ t (γ (clock o κ t) 0) E) :
    ∃ w, HasDerivAt (fun s => gauge (payload o κ γ s)) w t ∧
      w ≤ 3*cost M*(radius o κ t*o.h s*o.n t+o.φ t) := by
  have he := expense hl ha hs (hx.force hl hm hg (γ (clock o κ t) 1))
  have hr := radius_pos o κ t
  have hh := o.hpos ha
  have hc := cost_nonneg hl.one
  have hn := o.npos hx.active
  have hp := o.φpos hx.active
  have hd' : HasDerivAt (payload o κ γ)
      ((metric g m).force (clock o κ t,γ (clock o κ t) 0) (γ (clock o κ t) 1)*o.n t) t :=
    hd.dmomentum.comp t (dclock hx.active κ)
  obtain ⟨w,hw,hw'⟩ := dgauge hd' (by positivity : 0 ≤ cost M*
    (radius o κ t*o.h s*o.n t+o.φ t)) he
  exact ⟨w,hw,(le_abs_self w).trans (hw'.trans_eq (by ring))⟩

/-- Uniform for any part of a trajectory that stays in a replacement.
The angular domain may be arbitrarily small. -/
theorem substrip (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hs : s ≤ t) (hd : ∀ v ∈ Icc s t, Flight (metric g m) γ (clock o κ v))
    (hx : ∀ v ∈ Icc s t, ∃ e, Slip g o κ c θ v (γ (clock o κ v) 0) e)
    (hb : |γ (clock o κ s) 1| ≤ B) : |γ (clock o κ t) 1| ≤ box M B := by
  obtain ⟨_,ha⟩ := hx s (left_mem_Icc.mpr hs)
  have he := deriv_compare (f := fun u => gauge (payload o κ γ u)) (g := reserve o κ M s) hs
    (fun v hv => by
      obtain ⟨e,hs'⟩ := hx v hv
      obtain ⟨w,hw,hw'⟩ := change hl hm hg ha.active hv.1 (hd v hv) hs'
      exact ⟨_,_,hw,dreserve hs'.active κ M s,hw'⟩)
  exact gauge_bound (he.trans (reserve_le hl ha.active (ha.active.trans hs))) hb

theorem compact (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hr : Recover.Strip o κ c θ u k g) (hk : 1 ≤ k)
    (ha : o.a ≤ s) (hs : s ≤ t) (ht : t ≤ u)
    (hd : ∀ v ∈ Icc s t, Flight (metric g m) γ (clock o κ v))
    (hb : |γ (clock o κ s) 1| ≤ B) : |γ (clock o κ t) 1| ≤ box M B :=
  substrip hl hm hg hs hd
    (fun _ hv => ⟨_,slip hr hg hk ⟨ha.trans hv.1,hv.2.trans ht⟩ _⟩) hb

end
end Tidal.Impulse
