import Tidal.Slices.Population

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Slices
noncomputable section
open scoped NNReal

open Real Flux Selection Ribbon
open Turn (State Orbit)
open Generic (Recurs Station Survey Standard)
open scoped ENNReal
variable {T S C D s t r σ l : ℝ} {x y : State} {u : Base} {v : Screen}


/-- One family of departure times suffices over the whole interval.
The complete-era phase is exactly the same at each scale. -/
def Common (x : State) (C : ℝ) :=
  ∀ L : ℝ, ∃ t, ∃ u : Base, ∃ σ l, L ≤ t ∧ L ≤ u 0 ∧
    ∀ s ∈ Icc (0:ℝ) 2, Station (shift s x) C (exp s*t) (rescale s u) σ (l-s)

theorem Common.recurrence (h : Common x C) (hs : s ∈ Icc (0:ℝ) 2) :
    Recurs (shift s x) C := by
  intro L
  obtain ⟨t,u,σ,l,ht,hu,h⟩ := h (max L 1)
  simp only [max_le_iff] at ht hu
  exact ⟨_,_,_,_,ht.1.trans (le_mul_of_one_le_left (by linarith) (one_le_exp_iff.mpr hs.1)),
    show L ≤ u 0+s by linarith [hu.1,hs.1],h s hs⟩

theorem common (hc : 1 ≤ C) (hr : Recurs x C)
    (hh : ∀ᶠ t in atTop, shift 20 (flow t x) ∈ domain D)
    (hf : ∀ t ≥ 0, flow t x 1 = 0 → Present C D (flow t x)) : Common x (2*C) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 hh
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((eligible (2*C)).and
    ((eventually_ge_atTop (20:ℝ)).and (tendsto_log_atTop.eventually (eventually_ge_atTop 4))))
  intro L
  obtain ⟨t,v,ρ,r,ht,hv,g⟩ := hr (max L (max b a))
  simp only [max_le_iff] at ht hv
  have hp := zero_le_one.trans g.after
  have hd := g.member
  have h0 : flow t x 1 = 0 := by rw [g.same]; rfl
  obtain ⟨u,σ,l,hx,hs,hl,hp'⟩ := hf t hp h0 (g.same.symm ▸ hd.1.1)
    (g.same.symm ▸ hd.2) (hb t ht.2.1)
  have he : datum v r = datum u l := g.same.symm.trans hx
  have hu : v 0 = u 0 := congrFun he 0
  rw [hu] at hv
  have hi : High (u 0) := (ha _ hv.2.2).2
  refine ⟨t,u,σ,l,ht.1,hv.1,fun s h => ⟨g.after.trans
    (le_mul_of_one_le_left hp (one_le_exp_iff.mpr h.1)),?_,⟨?_,hs,plenty hi hc hp' h⟩,
      accept hi hc hl h,?_⟩⟩
  · rw [action s (mul_nonneg (exp_pos _).le hp),← mul_assoc,← exp_add,neg_add_cancel,
      exp_zero,one_mul,hx,send]
  · exact (ha _ (hv.2.2.trans (le_add_of_nonneg_right h.1))).1
  · have hk := g.law
    rw [Selection.record,z,he] at hk
    rwa [Selection.record,z,send,phase_eq]

end
end Tidal.Slices
