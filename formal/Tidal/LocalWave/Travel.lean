import Tidal.LocalWave.RealAxis

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LocalWave
noncomputable section
open scoped NNReal

open Bounds Strip Singular
variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {s : Scale α} {p : α → P} {a : α → ℝ} {ha : Late s a} {S : Submodule ℝ P}
  {u : α × ℝ → ℂ × P → State} {Q : α × ℝ → ℂ × P → ℂ}

namespace Wave

def Travel (w : Wave) (a r d : ℝ) :=
  ∀ x v : ℝ → ℝ, AEStronglyMeasurable v (volume.restrict (Ioi a)) →
    (∀ t > a, |x t| ≤ r ∧ |v t| ≤ speed t (w.y t (x t))) →
    IntegrableOn v (Ioi a) ∧ (∫ t in Ioi a, |v t|) ≤ d

theorem travel {w : Wave} {a r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |x| ≤ r → ∀ t ≥ a, inverse (w.y t x) ≤ C) :
    w.Travel a r (C * Real.exp (-a)) := by
  intro x v hv h'
  obtain ⟨hi,hb⟩ := tail zero_lt_one (t := a) (S := Ioi a) Subset.rfl
  have he (t : ℝ) (ht : t ∈ Ioi a) : |v t| ≤ C * decay 1 t := by
    have hs := h' t ht
    rw [decay,neg_one_mul,mul_comm]
    exact hs.2.trans (mul_le_mul_of_nonneg_left (h _ hs.1 _ (le_of_lt ht)) (Real.exp_pos _).le)
  have hm : IntegrableOn v (Ioi a) := by
    apply Integrable.mono' (hi.const_mul C) hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (Real.norm_eq_abs _).le.trans (he t ht)
  refine ⟨hm,(setIntegral_mono_on hm.abs (hi.const_mul C) measurableSet_Ioi he).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa [decay] using hb

end Wave

omit [FiniteDimensional ℂ P] in
theorem Model.density_bound
    (h : Model (Band.ray ha) (plane S) (Jets.axis P) u Q)
    (hp : Tiny s a p) (c : α → ℝ) :
    ∃ k, ∀ᶠ z in (s.space ℝ).l, ∀ t ≥ a z.1,
      LocalWave.inverse ((onRay u Q p c z.1).y t z.2) ≤ s.size k z.1 := by
  obtain ⟨k,hk⟩ := h.inverse
  refine ⟨k,?_⟩
  filter_upwards [ray_slice hp hk] with z hz t ht
  have hb := hz t ht
  rw [invn,Complex.norm_exp,Complex.neg_re] at hb
  exact hb

end
end Tidal.LocalWave
