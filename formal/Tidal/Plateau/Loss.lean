import Tidal.Plateau.Scalar

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant Spectral
open scoped Classical

variable {A C x : ℝ} {b : Logbook A C x} {i : ℕ} {t : ℝ} {s : Scale ℕ}

namespace Tilt

/-- Large errors need only a crude bound. No root of the normalized
cubic can be large compared with the geometric mean of their moduli. -/
theorem bounded_spread {σ : ℂ} (h : 1/2 ≤ ‖σ‖) : 0 ≤ spread σ ∧ spread σ ≤ 30 := by
  let d := 27/(4*σ)
  have hs : 0 < ‖σ‖ := by linarith
  have hd : ‖d‖ ≤ 27/2 := by
    unfold d
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_ofNat,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨u,v,w,hg⟩ := sorted d d
  have he : spread σ = ‖w‖/‖v‖ := by
    refine (span_eq (P := Root d d) one_ne_zero (hg.lower.trans hg.upper)
      (fun t => by simp only [one_mul]; exact hg.roots)).trans ?_
    rw [max_eq_right hg.upper,min_eq_right hg.lower]
  rw [he]
  have h₀ : d ≠ 0 := div_ne_zero (by norm_num)
    (mul_ne_zero (by norm_num) (norm_pos_iff.mp hs))
  have hv := norm_pos_iff.mpr (show v ≠ 0 from
    fun hv => h₀ (by rw [← hg.prod,hv]; ring))
  have hw := hv.trans_le (hg.lower.trans hg.upper)
  refine ⟨by positivity,(div_le_iff₀ hv).mpr ?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hw)
  have h₁ : w^3 = d*w+d := by
    have hr := hg.toSplit.right
    unfold Root at hr
    linear_combination hr
  have hl : ‖w‖ + 1 ≤ 30 := by linarith only [hd,hg.toSplit.right.bound]
  have h₂ : ‖w‖^3 ≤ ‖d‖*30 := by
    rw [← norm_pow,h₁]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith only [mul_le_mul_of_nonneg_left hl (norm_nonneg d)]
  rw [← hg.prod,norm_mul,norm_mul] at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right hg.upper (mul_pos hv hw).le]

open BianchiIX

variable {f : ℕ → ℝ} {σ : ℕ → ℂ}

/-- At fixed scale, the natural input size is the sum of a geometric
floor and an arbitrary instrument error. -/
def total (T : ℝ) (z : ℂ) := exp (-2*T) + ‖z‖

theorem total_pos (T : ℝ) (z : ℂ) : 0 < total T z := by unfold total; positivity

theorem track (r : b.Zoom s) (hf : ∀ i, f i ∈ b.band i) (hs : ∀ i, 1/2 ≤ ‖σ i‖) :
    ∀ᶠ i in s.u, |spread (σ i)-1-gaussMap^[i] x| ≤
      exp (10*s.height i)*total (b.area i) (σ i-S (here b f i)) := by
  let F i := σ i-S (here b f i)
  let G i := total (b.area i) (F i)
  let μ i := min (b.budget s i) (-log (G i)-s.height i)
  have hg i : 0 < G i := total_pos _ _
  rcases s.u.em (fun i => s.height i ≤ μ i) with h|h
  · have hh : Rate b s μ := ⟨h,.of_forall fun _ => min_le_left ..⟩
    have he : ∀ᶠ i in s.u, ‖F i‖ ≤ exp (-(μ i+s.height i)) := by
      filter_upwards with i
      refine le_trans (le_add_of_nonneg_left (exp_pos _).le : ‖F i‖ ≤ G i) ?_
      apply (log_le_iff_le_exp (hg i)).mp
      have ht : μ i ≤ -log (G i)-s.height i := min_le_right ..
      linarith only [ht]
    have hc : Sharp.CFast s μ F := parts.mpr
      ⟨.of_bound (he.mono fun _ e => (Complex.abs_re_le_norm _).trans e),
        .of_bound (he.mono fun _ e => (Complex.abs_im_le_norm _).trans e)⟩
    have hx := (from_signal r hh hf (σ := σ) hc).2.estimate
    filter_upwards [hx,r.area_close,s.top.eventually (eventually_gt_atTop 0)] with i hi ha hp
    rw [b.chain.rank,← sub_sub] at hi
    apply hi.trans
    change exp (-μ i) ≤ exp (10*s.height i)*G i
    rcases min_choice (b.budget s i) (-log (G i)-s.height i) with e|e
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (norm_nonneg _) : exp (-2*b.area i) ≤ G i) (exp_pos _).le)
      rw [show μ i = _ from e,← exp_add,exp_le_exp,Logbook.budget]
      linarith only [hp,(abs_le.mp ha).2]
    rw [show μ i = _ from e,← log_le_log_iff (exp_pos _) (mul_pos (exp_pos _) (hg i)),
      log_mul (exp_pos _).ne' (hg i).ne',log_exp,log_exp]
    linarith only [hp]
  filter_upwards [h,r.large,s.top.eventually (eventually_ge_atTop 4)] with i hi ha hp
  have hx := (b.chain.point.iter i).1
  obtain ⟨h₀,h₁⟩ := bounded_spread (hs i)
  have he : |spread (σ i)-1-gaussMap^[i] x| ≤ 32 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,h₀,h₁]
  apply he.trans
  have hh : -log (G i)-s.height i < s.height i :=
    lt_of_not_ge (fun hn => hi (le_min ha hn))
  change 32 ≤ exp (10*s.height i)*G i
  rw [← exp_log (hg i),← exp_add]
  exact le_trans (by linarith only [hh,hp]) (add_one_le_exp _)

end Tilt

namespace Logbook
open Tilt BianchiIX

theorem scalar_error (b : Logbook A C x) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i, ∀ σ : ℂ, 1/2 ≤ ‖σ‖ →
      |spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        Tilt.total (b.area i) (σ-S (body b.a b.θ t)) := by
  let P (i : ℕ) := b.band i × {z : ℂ // 1/2 ≤ ‖z‖}
  let _ : ∀ i, Nonempty (P i) := fun i => ⟨⟨⟨_,b.last_in i⟩,⟨1,by norm_num⟩⟩⟩
  obtain ⟨K,hk,h⟩ := b.uniform (P := P) (R := fun i p k =>
    |spread p.2-1-gaussMap^[i] x| ≤ exp k*Tilt.total (b.area i) (p.2.val-S (body b.a b.θ p.1)))
    (fun _ _ _ _ h hi => hi.trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr h) (total_pos _ _).le))
    (fun _ r p => Tilt.track (f := fun i => (p i).1) (σ := fun i => (p i).2)
      r (fun i => (p i).1.2) (fun i => (p i).2.2))
  exact ⟨K,hk,h.mono fun _ hi _ ht _ hs => hi ⟨⟨_,ht⟩,⟨_,hs⟩⟩⟩

end Logbook

namespace Actual
open Tilt BianchiIX

theorem stable_reading {g : Weaver.Metric} (p : Actual g b) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ (f : Axes b) τ, τ ∈ Icc (b.lead i) (b.beat i) →
      ∀ σ : ℂ, 1/2 ≤ ‖σ‖ →
      |spread σ-1-gaussMap^[i] x| ≤ exp (K*log (b.area i))*
        (exp (-2*b.area i) + ‖σ-f.signal g τ‖) := by
  obtain ⟨K,hk,h⟩ := b.scalar_error
  refine ⟨K,hk,?_⟩
  filter_upwards [h] with i hi f τ ht σ hs
  obtain ⟨hb,hτ⟩ := b.between ht
  let e := f.e (b.parameter τ)
  have hc := hi _ hb (Gauge.parity e σ) (by rwa [Gauge.norm])
  rw [parity,Tilt.total] at hc
  have he : f.signal g τ = Gauge.parity e (S (body b.a b.θ (b.parameter τ))) :=
    (congrArg (f.signal g) hτ.symm).trans (p.raw f (b.dated hb))
  rw [he,← Gauge.norm e (σ-_),map_sub,Gauge.equiv]
  exact hc

end Actual

end
end Tidal.Letter
