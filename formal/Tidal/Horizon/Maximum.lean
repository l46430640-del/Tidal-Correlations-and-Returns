import Tidal.Stability.Diagonal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Horizon
noncomputable section
open scoped NNReal

open Real Weaver
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {A B a b t s x y w z v P L : ℝ} {p : Point}
  {K : Set Point} {D : Point → ι → ℝ} {r c τ σ l : ℝ → ℝ}

/-- It suffices to test one inward curve for each component,
at the putative maximum. -/
def Test (D : Point → ι → ℝ) (K : Set Point) (L : ℝ) (p : Point) :=
  ∀ i, ∃ (z : ℝ → ℝ) (a : ℝ), z p.1 = p.2 ∧ (∀ᶠ s in 𝓝[<] p.1, (s,z s) ∈ K) ∧
    HasDerivAt (fun s => D (s,z s) i) a p.1 ∧ |a| ≤ L*‖D p‖

theorem vanishes (hk : IsCompact K) (hc : ContinuousOn D K)
    (hd : ∀ p ∈ K, D p ≠ 0 → Test D K L p) : EqOn D 0 K := by
  intro q hq
  let E (p : Point) := ‖D p‖/exp ((L+1)*p.1)
  have he : ContinuousOn E K :=
    hc.norm.div (continuous_const.mul continuous_fst).rexp.continuousOn (fun _ _ => (exp_pos _).ne')
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨q,hq⟩ he
  change D q = 0
  by_contra hn
  have hb : 0 < E p := (div_pos (norm_pos_iff.mpr hn) (exp_pos _)).trans_le (hm hq)
  have hv : 0 < ‖D p‖ := (div_pos_iff_of_pos_right (exp_pos _)).mp hb
  let f (t : ℝ) := E p*exp ((L+1)*t)
  have hf : f p.1 = ‖D p‖ := div_mul_cancel₀ _ (exp_pos _).ne'
  have hu : HasDerivAt f ((L+1)*‖D p‖) p.1 := by
    apply ((((hasDerivAt_id' p.1).const_mul (L+1)).exp).const_mul (E p)).congr_deriv
    rw [← hf]; unfold f; ring
  apply (lt_irrefl ‖D p‖)
  rw [pi_norm_lt_iff hv]
  intro i
  obtain ⟨z,a,hz,hz',ha,hl⟩ := hd p hp (norm_pos_iff.mp hv) i
  rw [Real.norm_eq_abs]
  apply lt_of_le_of_ne (norm_le_pi_norm (D p) i)
  intro h
  have hh : |D (p.1,z p.1) i| = f p.1 := by rw [hz,hf]; exact h
  have ht := Stability.touch ha hu hh (by
    filter_upwards [hz'] with s hs
    exact (norm_le_pi_norm (D (s,z s)) i).trans ((div_le_iff₀ (exp_pos _)).mp (hm hs)))
  linarith only [ht,hl,hv]

end
end Tidal.Horizon
