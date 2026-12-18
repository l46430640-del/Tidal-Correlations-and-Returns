import Tidal.Rest.Fit

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

def part (o : Orbit) (θ : ℝ → ℝ) (σ t u : ℝ) :=
  profile o σ u*Instant.factor σ (θ u)/lapse o t (θ t)^2

theorem split {o : Orbit} {u : ℝ} (hu : o.a ≤ u) (θ : ℝ → ℝ) (t : ℝ) :
    part o θ 1 t u + part o θ (-1) t u = (lapse o u (θ u)/lapse o t (θ t))^2 := by
  unfold part profile
  rw [← add_div,mul_assoc,mul_assoc,← mul_add,← decompose hu,← lapse_identity hu,div_pow]
theorem each {o : Orbit} {σ t : ℝ} (ht : o.a ≤ t) (θ : ℝ → ℝ) (hσ : |σ| = 1) :
    part o θ σ t t = (1+σ*tilt (o.s t) (θ t))/2 := by
  rw [part,profile,lapse_identity ht,mul_assoc,mul_div_mul_left _ _ (o.rpos ht).ne',
    div_eq_iff (both_pos ht _).ne']
  have hh := decompose ht (θ t)
  have hx := polarize ht (θ t)
  rcases (abs_eq zero_le_one).mp hσ with h|h <;> rw [h] <;> linarith only [hh,hx]

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {k x : ι → ℝ} {δ ε σ : ℝ} {H K X : s.K}

theorem shares (w : Quiet o θ v) (r : Local s o t H) (hd : Depth s θ t δ)
    (hu : Beyond s o t u) (hσ : |σ| = 1) :
    Read s (fun i => Instant.factor σ (θ (u i))/Instant.factor σ (θ (t i))) 1 := by
  obtain ⟨b,hb⟩ := of_bound s (f := fun i => Instant.factor σ (θ (t i))) (a := 1)
    (.of_forall fun i => by rw [abs_of_nonneg (share hσ _).1]; exact (share hσ _).2)
  have hδ := hd.1
  have hp := hb.lower (show 0 < δ^2/4 by positivity)
    (hd.2.mono fun _ he => positive_share hσ hδ he)
  have he := ((Read.const s σ).mul (w.angle r hu)).neg.half.add hb
  rw [mul_zero,neg_zero,zero_div,zero_add] at he
  have hh : Read s (fun i => Instant.factor σ (θ (u i))) b :=
    he.congr (.of_forall fun _ => by unfold Instant.factor; ring)
  simpa only [div_self hp.ne'] using hh.div hb hp.ne'

theorem Fit.powers (f : Fit s o θ t k x H K X ε) (r : Local s o t H)
    (hu : Beyond s o t u) (hσ : |σ| = 1) :
    ∃ b, Read s (fun i => profile o σ (u i)/profile o σ (t i)) b ∧
      Read s (fun i => exp (law (k i) (σ*ε) (elapsed o (t i) (u i)))) b := by
  have hc : ∀ᶠ i in s.u, law (k i) (σ*ε) (elapsed o (t i) (u i)) ≤ 0 := by
    filter_upwards [r.starts,hu,f.range] with i hi hh hx
    have hl : 0 ≤ elapsed o (t i) (u i) :=
      mul_nonneg (o.hpos hi.active).le (sub_nonneg.mpr hh.1)
    exact (law_bound hx (by rw [abs_mul,hσ,f.sign,one_mul]) hl).trans (neg_nonpos.mpr hl)
  obtain ⟨b,hb⟩ := of_bound s (a := 1)
    (f := fun i => exp (law (k i) (σ*ε) (elapsed o (t i) (u i)))) (by
      filter_upwards [hc] with i hi
      rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr hi)
  have ha := (f.logs r hu σ).abs
  rw [abs_zero] at ha
  refine ⟨b,hb.adjust ha ?_,hb⟩
  filter_upwards [r.starts,hu,hc] with i hi hh he
  have ht := hi.active
  have hv := ht.trans hh.1
  have hl : logProfile o σ (u i) ≤ logProfile o σ (t i) :=
    log_le_log (profile_pos hv _) (mul_le_mul (o.R_le ht hh.1)
      (decrease ht hh.1 hσ) (beam_pos ..).le (o.rpos ht).le)
  have hb' := exp_stable (sub_nonpos.mpr hl) he
  rw [exp_sub,logProfile,logProfile,exp_log (profile_pos hv _),exp_log (profile_pos ht _)] at hb'
  exact hb'

theorem Fit.single (f : Fit s o θ t k x H K X ε) (w : Quiet o θ v)
    (r : Local s o t H) (hd : Depth s θ t δ) (hu : Beyond s o t u) (hσ : |σ| = 1) :
    ∃ b, Read s (fun i => part o θ σ (t i) (u i)) b ∧
      Read s (fun i => mode (k i) (x i) (σ*ε) (elapsed o (t i) (u i))) b := by
  obtain ⟨b,hb,he⟩ := f.powers r hu hσ
  have hp := (((Read.one s).add ((Read.const s (σ*ε)).mul f.ratio)).half).mul he
  have hh := ((((Read.one s).add ((Read.const s σ).mul f.tilt)).half).mul hb).mul
    (shares w r hd hu hσ)
  rw [mul_one,← mul_assoc (s.embed σ),← map_mul] at hh
  refine ⟨_,hh.congr ?_,hp⟩
  filter_upwards [r.starts,hd.2] with i hi hx
  have ha := profile_pos hi.active σ
  have hδ := hd.1
  have hm : 0 < Instant.factor σ (θ (t i)) :=
    lt_of_lt_of_le (by positivity) (positive_share hσ hδ hx)
  rw [← each hi.active θ hσ,part,part]
  field_simp

end
end Tidal.Rest
