import Tidal.Sensor.Reading

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX

/-- The usable exponent is limited only by two and the stated noise
budget, uniformly over all launches and the entire sampling band. -/
theorem resolution (A C : ℝ) {d η c : ℝ} (hd : 0 < d) (hc : 0 < c)
    (hc₂ : c < 2) (hcη : c < η) (B : ℝ) :
    ∃ m : ℕ, ∀ {x} {b : Logbook A C x} {g}, Clear d b → Actual g b →
      ∀ i ≥ m, ∀ τ ∈ b.windowAt i, ∀ (f : Axes b) (N : Mat),
        b.start.G^2 * Optics.weight (f.weyl g τ-N) ≤ B^2 * exp ((2-η)*epoch b τ) →
        |Dial.q N-1-gaussMap^[i] x| ≤ exp (-(c*epoch b τ)) := by
  obtain ⟨K,hK,m,h⟩ := accurate A C hd one_pos 0
  obtain ⟨j,hj⟩ := budget (K := K) (sub_pos.mpr hcη) B
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Selection.log_dominated 1 (K/(2-c)))
  obtain ⟨k,hk⟩ := exists_nat_gt L
  refine ⟨max m (max j (k+1)),?_⟩
  intro x b g hb p i hi τ ht f N he
  obtain ⟨hu,hv⟩ := max_le_iff.mp hi
  obtain ⟨hj',hk'⟩ := max_le_iff.mp hv
  have h₀ := was_later hk' ht
  have h₁ : 0 ≤ epoch b τ := (Nat.cast_nonneg _).trans h₀
  have hd := hL _ (hk.le.trans h₀)
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr hc₂)] at hd
  let Δ := b.start.G^2*Optics.weight (f.weyl g τ-N)
  have ha : max 1 Δ ≤ exp (2*epoch b τ-K*log (epoch b τ)-c*epoch b τ) := by
    refine max_le (one_le_exp_iff.mpr (by linarith only [hd])) ?_
    apply he.trans
    rw [exp_sub,le_div_iff₀ (exp_pos _),mul_assoc,← exp_add,
      show (2-η)*epoch b τ+c*epoch b τ = (2-(η-c))*epoch b τ by ring]
    exact hj b i hj' τ ht
  have hE : Δ ≤ exp (2*epoch b τ-K*log (epoch b τ)) := (le_max_right _ _).trans
    (ha.trans (exp_le_exp.mpr (sub_le_self _ (mul_nonneg hc.le h₁))))
  apply (h hb p i hu τ ht f N hE _ (by rw [sub_self,abs_zero]; positivity)).2.2.trans
  apply (mul_le_mul_of_nonneg_left ha (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

end Sensor

end
end Tidal.Letter
