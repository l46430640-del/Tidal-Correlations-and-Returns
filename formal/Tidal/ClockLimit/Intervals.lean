import Tidal.ClockLimit.Near

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall

theorem regular (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (d : Bool) {n : ι → ℕ} (hn : Tendsto n l atTop)
    {a : ι → Launch} (hb : Tendsto a l (𝓝 b))
    {u : ι → ℝ} (hu : Tendsto u l (𝓝 t)) (he : ∀ᶠ i in l, s.A ≤ u i) (ht : s.A ≤ t) :
    Tendsto (fun i => elapsed (change s (hY (n i))) d (a i) (u i)) l
      (𝓝 (elapsed s d b t)) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have h₀ : 0 < t+1-s.A := by linarith
  have h₁ := (derivative s d b ht).continuousAt.tendsto.comp hu
  have hh := rates hY ha d hn hb (t+1) (div_pos (half_pos hδ) h₀)
  filter_upwards [he,hu.eventually (gt_mem_nhds (lt_add_one t)),hh,
    Metric.tendsto_nhds.mp h₁ _ (half_pos hδ)] with i hi hi' hr hv
  have hq := paired (A := s.A) (B := t+1)
    (fun _ hy => derivative (change s (hY (n i))) d (a i) hy.1)
    (fun _ hy => derivative s d b hy.1) ((zero ..).trans (zero ..).symm) hr ⟨hi,hi'.le⟩
  have hb' := hq.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hi'.le s.A)
    (div_pos (half_pos hδ) h₀).le)
  rw [div_mul_cancel₀ _ h₀.ne'] at hb'
  exact (dist_triangle _ (elapsed s d b (u i)) _).trans_lt
    ((add_lt_add_of_le_of_lt hb' hv).trans_eq (add_halves δ))

variable {K : Set Launch}

def band (s : Model) (K : Set Launch) (B : ℝ) : Set (Launch × ℝ) := K ×ˢ Icc s.A B

theorem uniform (hY : ∀ n, Solution s.P (Y n)) (ha : Prescription.Asymptotic s.A Y s.g)
    (d : Bool) (hK : IsCompact K) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ K, ∀ t ∈ Icc s.A B,
      dist (elapsed (change s (hY n)) d b t) (elapsed s d b t) < ε := by
  suffices H : ∀ᶠ n in atTop, ∀ z ∈ band s K B,
      dist (elapsed (change s (hY n)) d z.1 z.2) (elapsed s d z.1 z.2) < ε from
    H.mono fun _ hi b hb t ht => hi (b,t) ⟨hb,ht⟩
  apply compact (hK.prod isCompact_Icc)
  rintro ⟨b,t⟩ ⟨_,ht⟩
  let L := (atTop : Filter ℕ) ×ˢ 𝓝[band s K B] (b,t)
  have hf : Tendsto Prod.fst L atTop := tendsto_fst
  have hg : Tendsto Prod.snd L (𝓝 (b,t)) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hb := continuous_fst.continuousAt.tendsto.comp hg
  have hu := continuous_snd.continuousAt.tendsto.comp hg
  have hm : ∀ᶠ z in L, z.2 ∈ band s K B := tendsto_snd.eventually eventually_mem_nhdsWithin
  have he : ∀ᶠ z in L, s.A ≤ z.2.2 := hm.mono fun _ hz => hz.2.1
  have h' := regular hY ha d hf hb hu he ht.1
  have h'' := regular (s := s) (Y := fun _ => s.g) (fun _ => s.solution)
    (Prescription.reflexive s.g s.A) d hf hb hu he ht.1
  exact (h'.dist h'').eventually (gt_mem_nhds (show dist (elapsed s d b t) (elapsed s d b t) < ε
    by simpa only [dist_self] using hε))

end
end Tidal.ClockLimit
