import Tidal.Island.Fall
import Tidal.Impulse.Arrival
import Tidal.Scattering.FinalGauge

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Voyage
noncomputable section
open scoped NNReal

open Real Pilot Quadrature Reduced Landing Horizon
open scoped ContDiff ENat
variable {o : Turn.Orbit} {m : Charge} {g G : World} {κ c θ P A B x y s t u E M : ℝ}
  {γ : ℝ → Plane} {R : ℝ → ℝ} {p : Plane}
open Impulse

theorem radial_slip (h : Radial o κ c θ P g) (ht : o.a ≤ t) (x : ℝ) :
    Slip g o κ c θ t x 0 := by
  have hh := h.slices _ ht
  have he : Weighted.Control 1 1 x (fun _ => 0) 0 := by
    simpa using (Weighted.Control.const (w := 1) (k := 1) (x := x) 0)
  refine ⟨ht,zero_le_one,(radius_pos ..).le,sq_nonneg _,he.cong ?_,he.cong ?_,he.cong ?_,he.cong ?_⟩
  · exact .of_forall fun y => sub_eq_zero.mpr (congrArg (fun d : Collar.Piece => d.p .f y) hh)
  · exact .of_forall fun y => sub_eq_zero.mpr (congrArg (fun d : Collar.Piece => d.q y) hh)
  · apply Eventually.of_forall; intro y
    have hh' : exp (g.ell (clock o κ t,y)) = o.n t :=
      congrArg (fun d : Collar.Piece => d.p .n y) hh
    apply sub_eq_zero.mpr
    rw [← hh',log_exp]
  exact .of_forall fun y => sub_eq_zero.mpr (congrArg (fun d : Collar.Piece => d.d y) hh)

def Travels (g : World) (m : Charge) (A : ℝ) (γ : ℝ → Plane) :=
  ∀ t ≥ A, Flight (metric g m) γ t

theorem budget (h : Radial o κ c θ P g) (hl : Limit o κ c M) (hm : Fixed m M)
    (hf : Travels g m (clock o κ o.a) γ) (hb : |γ (clock o κ o.a) 1| ≤ B)
    (ht : o.a ≤ t) : |γ (clock o κ t) 1| ≤ box M B :=
  substrip hl hm h.toSolution ht
    (fun _ hu => hf _ (time_mono le_rfl hu.1 _)) (fun _ hu => ⟨0,radial_slip h hu.1 _⟩) hb

theorem momentum (h : Radial o κ c θ P g) (hl : Limit o κ c M) (hm : Fixed m M)
    (hf : Travels g m (clock o κ o.a) γ) (hb : |γ (clock o κ o.a) 1| ≤ B) :
    ∃ L, Tendsto (payload o κ γ) atTop (𝓝 L) ∧ |L| ≤ box M B := by
  let D := cost M*(1+box M (box M B))
  let r (u) := D*(o.h o.a*radius o κ u + 2*o.n u)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h₁ : Tendsto (radius o κ) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (Reduced.top o κ)
    simpa using! ((h₁.const_mul (o.h o.a)).add ((Scattering.lapse_limit o).const_mul 2)).const_mul D
  have hd : 0 ≤ D := by
    have hc := cost_nonneg hl.one
    unfold D box; positivity
  have hh (s) (hs : o.a ≤ s) t (ht : s ≤ t) :
      |payload o κ γ t-payload o κ γ s| ≤ r s-r t := by
    apply (drift hl hm h.toSolution ht (γ := γ)
      (fun _ hu => hf _ (time_mono le_rfl (hs.trans hu.1) _))
      (fun _ hu => ⟨0,radial_slip h (hs.trans hu.1) _⟩) (budget h hl hm hf hb hs)).trans
    have he : radius o κ t ≤ radius o κ s :=
      exp_le_exp.mpr (neg_le_neg (time_mono hs ht _))
    exact (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (o.h_le le_rfl hs) (sub_nonneg.mpr he)) _) hd).trans_eq
      (by unfold r; ring)
  obtain ⟨L,hL,_⟩ := Horizon.convergence hr hh
  exact ⟨L,hL,le_of_tendsto hL.abs ((eventually_ge_atTop o.a).mono
    fun _ ht => budget h hl hm hf hb ht)⟩

end
end Tidal.Voyage
