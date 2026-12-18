import Tidal.Stability.Touch

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! At a maximum of the exponentially weighted, clipped error
we compare the growing exponential with a single component. -/

abbrev Point := ℝ × ℝ

variable {ι : Type} [Fintype ι] {D : Point → ι → ℝ}
  {L r k t x : ℝ} {g : ℝ → ℝ}

/-- Only the derivative at the endpoint of each trial curve enters. -/
def Bound (D : Point → ι → ℝ) (L : ℝ) (t x : ℝ) :=
  ∀ i, ∃ (c : ℝ → ℝ) (a : ℝ), c t = x ∧ HasDerivAt (fun u => D (u,c u) i) a t ∧
    |a| ≤ L * ‖D (t,x)‖

theorem contact (hk : L < k) (hg : HasDerivAt g (k*g t) t)
    (hc : ContinuousAt (fun u => ‖D (u,x)‖) t)
    (hb : ∀ᶠ u in 𝓝[<] t, g u < r ∧ ∀ y, min ‖D (u,y)‖ r ≤ g u)
    (he : min ‖D (t,x)‖ r = g t)
    (hd : ‖D (t,x)‖ ≤ r → Bound D L t x) : g t ≤ 0 := by
  by_contra! h
  have h1 := clipped hc hg (hb.mono fun u hu => ⟨hu.2 x,hu.1⟩)
  have hr := h1.trans (he ▸ min_le_right _ r)
  rw [min_eq_left hr] at he
  apply lt_irrefl (g t)
  conv_lhs => rw [← he]
  rw [pi_norm_lt_iff h]
  intro i
  obtain ⟨c,a,ht,ha,hl⟩ := hd hr i
  rw [Real.norm_eq_abs]
  refine lt_of_le_of_ne ((norm_le_pi_norm (D (t,x)) i).trans_eq he) ?_
  intro hi
  have h2 : |D (t,c t) i| = g t := ht ▸ hi
  have hu := touch ha hg h2 (hb.mono fun u hu =>
    (norm_le_pi_norm (D (u,c u)) i).trans ((min_le_iff.mp (hu.2 _)).resolve_right hu.1.not_ge))
  rw [he] at hl
  exact (mul_lt_mul_of_pos_right hk h).not_ge (hu.trans hl)

end
end Tidal.Stability
