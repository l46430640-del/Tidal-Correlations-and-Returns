import Tidal.Volterra.Run

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Volterra
open scoped Classical ContDiff
variable {E : Type} [NormedAddCommGroup E]

variable [NormedSpace ℝ E] {P : Type} [MetricSpace P]

/-- The parameter set of exact solutions need not contain the limit
parameter. Joint continuity of the rates at its graph suffices. -/
theorem rate_limit {A : Set P} {p : P} {x : P → ℝ → E} {v : P × ℝ → E}
    {t : ℝ} (ht : 0 ≤ t) (hp : p ∈ closure A)
    (hx : ∀ s ≥ 0, ContinuousAt (fun q => x q s) p)
    (hv : ContinuousAt v (p,t))
    (hd : ∀ q ∈ A, ∀ s ≥ 0, HasDerivWithinAt (x q) (v (q,s)) (Ici 0) s) :
    HasDerivWithinAt (x p) (v (p,t)) (Ici 0) t := by
  obtain h : (𝓝[A] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
  rw [hasDerivWithinAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp hv ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)]
    with s hs hs'
  have hc : ContinuousAt (fun q => ‖x q s - x q t - (s - t) • v (p,t)‖) p :=
    (((hx s hs).sub (hx t ht)).sub continuousAt_const).norm
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := A)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)]
    with q hq hq'
  have h0 : uIcc t s ⊆ Ici 0 := (convex_Ici _).ordConnected.uIcc_subset ht hs
  have hb : uIcc t s ⊆ ball t δ :=
    (convex_ball t δ).ordConnected.uIcc_subset (mem_ball_self hδ) hs'
  have hf (u) (hu : u ∈ uIcc t s) := ((hd q hq u (h0 hu)).sub
    (((hasDerivAt_id' u).smul_const (v (p,t))).hasDerivWithinAt)).mono h0
  have he' := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf (C := ε) (fun u hu => by
      rw [one_smul,← dist_eq_norm_sub]
      exact (hh (show dist (q,u) (p,t) < δ from max_lt hq' (hb hu))).le)
    left_mem_uIcc right_mem_uIcc
  simpa only [Pi.sub_apply,sub_smul,sub_sub_sub_comm (x q s) (s • v (p,t))] using he'

end
end Tidal.Photon
