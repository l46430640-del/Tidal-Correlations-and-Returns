import Tidal.Chronicles.Cut
import Tidal.Cutoff.Passage
import Tidal.Prism.Flat

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

open Passage Surge

theorem enclose {i : ℕ} (hb : Band a i) (ht : t ∈ arc a i) (hu : |a.o.s t| < width a i) :
    t ∈ Ioo (incoming a i) (outgoing a i) := by
  rw [← abs_dir a i,abs_lt,← hb.edges.1,← hb.edges.2] at hu
  exact ⟨oriented hb.left.1.arc ht hu.1,oriented ht hb.right.1.arc hu.2⟩

theorem narrow (K : ℝ) : ∀ᶠ t : ℝ in atTop, K+18*log (log t) < t/8 := by
  filter_upwards [Shadow.dominates (by norm_num : (0:ℝ) < 1/288) 1 1,
    eventually_gt_atTop 1,eventually_ge_atTop (16*K)] with t he ht hk
  rw [one_mul,pow_one] at he
  have hh := log_lt_log (zero_lt_one.trans ht) he
  rw [log_exp] at hh
  linarith [log_le_sub_one_of_pos (log_pos ht)]

theorem brackets (h : Controlled a C) (hc : Timing.Chain a x J C) (p : Path a.o γ δ)
    (m : Device) :
    ∀ᶠ i in atTop, m.times a γ i ∈ Ioo (incoming a i) (outgoing a i) := by
  cases m with
  | length b =>
    filter_upwards [Transits.peaks h p,bands a] with i hi hb
    refine enclose hb hi.1.arc ?_
    have he := hi.1.middle
    rw [Taub.ξ] at he
    change |a.o.s (peak a γ i)| < _
    rw [eq_neg_of_add_eq_zero_left he,abs_neg]
    exact hi.1.inside
  | curvature =>
    obtain ⟨A,hA⟩ := Cutoff.passagePosition C p.margin
    have hd := a.diverges.comp (tendsto_sub_atTop_nat 1)
    filter_upwards [Transits.tail a p.away,Transits.spans p h,bands a,
      hd.eventually ((eventually_ge_atTop A).and (narrow (log (24*512^2/δ)+18*log 3))),
      eventually_gt_atTop 0] with i ht hi hb hw hp
    have hu := hi.negative
    refine enclose hb hu.1 ?_
    have hh := hA a x J hc (i-1) hw.1
    have hg := Prism.spread h (i-1)
    rw [Nat.sub_add_cancel hp] at hh hg
    exact (hh _ hu.1 _ (ht _ hu.1) h hu.2).trans_lt (hw.2.trans_le hg)

end
end Tidal.Chronicles
