import Tidal.Impulse.Compact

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

theorem two_sided {h : ℝ → ℝ} (hs : s ≤ t)
    (hd : ∀ v ∈ Icc s t, ∃ l r, HasDerivAt f l v ∧ HasDerivAt h r v ∧ |l| ≤ r) :
    |f t - f s| ≤ h t - h s := by
  rw [abs_le]
  constructor
  · have he := deriv_compare (f := -f) (g := h) hs (fun v hv => by
      obtain ⟨l,r,hl,hr,hb⟩ := hd v hv
      exact ⟨_,_,hl.neg,hr,(neg_le_abs _).trans hb⟩)
    simp only [Pi.neg_apply] at he
    linarith only [he]
  exact deriv_compare hs (fun v hv => by
    obtain ⟨l,r,hl,hr,hb⟩ := hd v hv
    exact ⟨_,_,hl,hr,(le_abs_self _).trans hb⟩)

def remnant (o : Orbit) (κ M B s t : ℝ) :=
  (1+box M B)/3 * reserve o κ M s t

theorem drift (hl : Limit o κ c M) (hm : Fixed m M) (hg : Quadrature.Solution P g)
    (hs : s ≤ t) (hd : ∀ v ∈ Icc s t, Flight (metric g m) γ (clock o κ v))
    (hx : ∀ v ∈ Icc s t, ∃ e, Slip g o κ c θ v (γ (clock o κ v) 0) e)
    (hb : |γ (clock o κ s) 1| ≤ B) :
    |γ (clock o κ t) 1-γ (clock o κ s) 1| ≤ cost M*(1+box M B)*
      (o.h s*(radius o κ s-radius o κ t)+2*(o.n s-o.n t)) := by
  have ha := (hx s (left_mem_Icc.mpr hs)).choose_spec.active
  apply le_trans (b := remnant o κ M B s t-remnant o κ M B s s) _
    (le_of_eq (by unfold remnant reserve; ring))
  apply two_sided (f := payload o κ γ) hs
  intro v hv
  obtain ⟨_,he⟩ := hx v hv
  have hh := o.hpos ha
  have hr := radius_pos o κ v
  have hn := o.npos he.active
  have hp := o.φpos he.active
  have hc := cost_nonneg hl.one
  have hρ := substrip hl hm hg hv.1 (fun u hu => hd u ⟨hu.1,hu.2.trans hv.2⟩)
    (fun u hu => hx u ⟨hu.1,hu.2.trans hv.2⟩) hb
  refine ⟨_,_,(hd v hv).dmomentum.comp v (dclock he.active κ),
    (dreserve he.active κ M s).const_mul ((1+box M B)/3),?_⟩
  apply (expense hl ha hv.1 (he.force hl hm hg _)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hρ _)
    (by positivity)).trans_eq (by ring)

end
end Tidal.Impulse
