import Tidal.Sensor.Decision
import Tidal.Watch.Ledger

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

open Crossover Sensor
variable {δ d C σ l c η : ℝ} {u : Flux.Base} {D : Set ℝ}

namespace Family

/-- One early reading per side, rounded to the size of the perturbation,
predicts the first different bit, including the integer offset. -/
theorem early (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∃ H > 0, ∀ J ≥ H, Tendsto (fun ε => Watch.lead J ε/horizon ε) (𝓝[D] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[D] 0, let a := Watch.lead J ε
        let x := Selection.record u l
        let y := phases u l D ε
        a < Crossover.gap x y ∧ ∀ P Q, p.Images η B ε a P Q → Predicts x y a P Q ε := by
  have h := p.selection.law
  obtain ⟨K,hK,hu⟩ := p.tolerance hη B
  refine ⟨K+2,by positivity,fun J hJ => ?_⟩
  obtain ⟨_,hs,ha⟩ := h.toShared.early (show 0 < J by linarith)
  have hl := nhdsWithin_mono 0 h.positive
  refine ⟨hs,?_⟩
  filter_upwards [hu,ha,hs.eventually_lt h.toTrack.lifetime zero_lt_one,
    (horizon_top.mono_left hl).eventually (eventually_gt_atTop 0),
    self_mem_nhdsWithin,h.base.logs.filter_mono hl] with ε he hm hh hp hx hv
  refine ⟨Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hp).mp hh),?_⟩
  intro P Q hq
  have hc : J*log (m ε) ≤ Watch.lead J ε := Nat.le_ceil _
  have hb : 0 < log (m ε) := zero_lt_one.trans_le hv.1
  have h₀ := mul_le_mul_of_nonneg_right hJ hb.le
  have hi := he _ (by nlinarith) hm.1 P Q hq
  have ht := hm.2 _ hc
  have ht' := hi.2.1 (m ε) (by linarith)
  rwa [m,neg_neg,exp_log (h.positive hx)] at ht'

/-- At fraction θ of the agreement scale the sharp precision
exponent for the two scalar reports is 1-θ (strict inequalities). -/
theorem precision (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ)
    {f : ℝ → ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hs : Tendsto (fun ε => f ε/horizon ε) (𝓝[D] 0) (𝓝 θ)) (q : ℝ) :
    ∀ᶠ ε in 𝓝[D] 0, ∀ P Q, p.Images η B ε (f ε) P Q →
      (1 < θ+q → Predicts (Selection.record u l) (phases u l D ε) (f ε) P Q (ε^q)) ∧
      (θ+q < 1 → p.Overlap η B (f ε) P Q (ε^q)) := by
  have h := p.selection.law
  have hl := nhdsWithin_mono 0 h.positive
  have ht := horizon_top.mono_left hl
  have hf : Tendsto f (𝓝[D] 0) atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hs.pos_mul_atTop hθ ht).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with ε he
    exact div_mul_cancel₀ _ he.ne'
  obtain ⟨K,hK,hu⟩ := p.tolerance hη B
  filter_upwards [hu,h.toShared.trade hf hs hθ' q (K+2),self_mem_nhdsWithin,
    h.base.logs.filter_mono hl] with ε he hm hx hv P Q hp
  have h1 := hm.1 hθ
  have h2 := hv.1
  have h3 : K ≤ K*log (m ε) := le_mul_of_one_le_right hK.le h2
  have hi := he _ (by linarith) hm.2.1 P Q hp
  rw [show ε^q = exp (-(q*m ε)) by rw [rpow_def_of_pos (h.positive hx),m]; congr 1; ring]
  exact ⟨fun h => hi.2.1 _ (by linarith [hm.2.2.1 h]),fun h =>
    hi.2.2 _ (by linarith [hm.2.2.2 h])⟩

end Family

/-- Uniform in the length N. The change of scale uses only the
observed first discrepancy, not the nominal amplitude. -/
theorem Law.by_gap {x : ℝ} {Y : ℝ → ℝ} (h : Law x Y D) (α : ℝ) (hα : 0 < α) :
    ∀ᶠ ε in 𝓝[D] 0, ∀ n : ℕ, 0 < n →
      |fraction x (Y ε) n - ramp (Crossover.gap x (Y ε)) n| < α := by
  have ht := h.toTrack.lifetime
  have hs : Tendsto (fun ε => horizon ε/Crossover.gap x (Y ε)) (𝓝[D] 0) (𝓝 1) := by
    simpa only [inv_div,inv_one] using ht.inv₀ one_ne_zero
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.toTrack.uniform _ (half_pos hα),
    Metric.tendsto_nhds.mp hs _ hα,ht.eventually_const_lt zero_lt_one,
    (horizon_top.mono_left (nhdsWithin_mono _ h.positive)).eventually (eventually_ge_atTop 0)]
    with ε hu hv hi hp n hn
  have hg : 0 < Crossover.gap x (Y ε) := Nat.pos_of_ne_zero fun he => by simp [he] at hi
  have hw := hu n hn
  rw [Real.dist_eq,zero_sub,abs_neg] at hw
  rw [Real.dist_eq] at hv
  refine (abs_sub_le _ (ramp (horizon ε) n) _).trans_lt ?_
  rw [abs_sub_comm (ramp (horizon ε) n)]
  linarith only [hw,hv,ramp_move hg hp hn]

/-- From two rounded readings infer the first different bit exactly
and the entire mismatch curve up to vanishing absolute error. -/
theorem Family.forecast (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∃ J > 0, ∀ α > 0, ∀ᶠ ε in 𝓝[D] 0,
      let a := Watch.lead J ε
      ∀ P Q, p.Images η B ε a P Q →
        ∀ r s, |r-P| ≤ ε → |s-Q| ≤ ε →
        ∀ (b : Logbook (u 0) C (Selection.record u l)) (e : Logbook (u 0) C (phases u l D ε)),
        let j := Crossover.gap r s
        First (differs r s) j ∧ 0 < j ∧ first b e = a+j ∧
          ∀ n, 0 < n → |unequal b e n - ramp (a+j : ℕ) n| < α := by
  obtain ⟨J,hj,hJ⟩ := p.early hη B
  have he := (hJ J le_rfl).2
  refine ⟨J,hj,fun α hα => ?_⟩
  filter_upwards [he,p.selection.law.by_gap _ hα] with ε h hu
  dsimp only
  intro P Q hi r s hr hs b e
  obtain ⟨ha,hb⟩ := (h.2 P Q hi).index b e hr hs
  rw [Letter.first_eq] at hb
  refine ⟨ha,?_,by rw [Letter.first_eq,hb],?_⟩
  · exact Nat.pos_of_ne_zero fun h₀ => by rw [h₀,add_zero] at hb; exact h.1.ne hb.symm
  rw [unequal_eq,← hb]
  exact hu

end
end Tidal.Letter
