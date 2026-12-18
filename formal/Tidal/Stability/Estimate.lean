import Tidal.Stability.Diagonal

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! On the compact slab, choose a Lipschitz constant in the
unit tube around the reference solution and its gradient. -/

variable {ι : Type} [Fintype ι] {A B P e t : ℝ}
  {E : System ι} {f g : Point → Vec ι}

theorem tangent (hf : Sol E P f) (hg : Sol E P g) {p : Point} {L : ℝ}
    (h : ‖source E (data g p,X f p)-source E (data f p,X f p)‖ ≤ L*‖(g-f) p‖) :
    Bound (g-f) L p.1 p.2 := by
  intro i
  let b := E.V (data g p) i
  refine ⟨line p b,(source E (data g p,X f p)-source E (data f p,X f p)) i,
    by simp [line],?_,(norm_le_pi_norm _ i).trans h⟩
  apply ((frozen hg p i b).sub (frozen hf p i b)).congr_deriv
  simp only [source,b,Pi.sub_apply,Pi.mul_apply]
  ring

theorem comparison (hf : Sol E P f) (A B : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ g, Sol E P g → ∀ p ∈ slab A B P, ‖(g-f) p‖ ≤ 1 →
      Bound (g-f) L p.1 p.2 := by
  let _ := FiniteDimensional.proper ℝ (Basis ι × Vec ι)
  let a := fun p => (data f p,X f p)
  have ha : Continuous a := (continuous_fst.prodMk hf.smooth.continuous).prodMk
    (smooth_D hf.smooth _).continuous
  have hs := ((compact A B P).image ha).cthickening (r := 1)
  obtain ⟨L,hL⟩ := (smooth_source E).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  refine ⟨L,L.coe_nonneg,fun g hg p hp h => tangent hf hg ?_⟩
  have hx : ‖(data g p,X f p)-a p‖ = ‖(g-f) p‖ := by
    simp [a,data,Prod.norm_def]
  rw [← hx]
  have hu := mem_image_of_mem a hp
  apply hL.norm_sub_le _ (Metric.self_subset_cthickening _ hu)
  apply Metric.closedBall_subset_cthickening hu 1
  rw [Metric.mem_closedBall,dist_eq_norm,hx]
  exact h

/-- The exponent depends only on f, the equation and the time slab.
No bound on g or any of its derivatives is required. -/
theorem estimate (hp : 0 < P) (hf : Sol E P f) (A B : ℝ) :
    ∃ k > (0:ℝ), ∀ g, Sol E P g → ∀ e ≥ (0:ℝ), (∀ x ∈ Icc 0 P, ‖g (A,x)-f (A,x)‖ ≤ e) →
      ∀ t ∈ Icc A B, ∀ x, min ‖g (t,x)-f (t,x)‖ 1 ≤ e*exp (k*(t-A)) := by
  obtain ⟨L,hL,hs⟩ := comparison hf A B
  obtain ⟨k,hk⟩ := exists_gt L
  refine ⟨k,hL.trans_lt hk,fun g hg _ he hi _ ht x => ?_⟩
  exact principle (D := g-f) hp (hL.trans_lt hk) hk he (hg.smooth.continuous.sub hf.smooth.continuous)
    (fun s => (hg.period s).sub (hf.period s)) hi (hs _ hg) ht x

theorem unique_past (hp : 0 < P) (hf : Sol E P f) (hg : Sol E P g)
    (he : ∀ x, g (A,x) = f (A,x)) (ht : A ≤ t) (x : ℝ) : g (t,x) = f (t,x) := by
  obtain ⟨k,_,h⟩ := estimate hp hf A t
  have hh := h g hg 0 le_rfl (fun y _ => by simp [he y]) t (right_mem_Icc.mpr ht) x
  simpa [min_le_iff,sub_eq_zero,not_le_of_gt zero_lt_one] using hh

end
end Tidal.Stability
