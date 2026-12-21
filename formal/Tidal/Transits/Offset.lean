import Tidal.Transits.Optical

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {o : Orbit} {i j : ℕ} {C τ t u v θ z d δ x y : ℝ}
variable {γ ψ : ℝ → ℝ} {b : Bool}

open Passage Sheets

theorem d_offset (hx : sin x ≠ 0) : HasDerivAt Taub.offset (1/sin x) x := by
  have hp : 0 < 1+cos x := by nlinarith [sin_sq_add_cos_sq x,sq_pos_of_ne_zero hx]
  have hs := (hasDerivAt_sin x).log hx
  have hc := ((hasDerivAt_cos x).const_add 1).log hp.ne'
  have he : Taub.offset =ᶠ[𝓝 x] (fun y => log (sin y)-log (1+cos y)) := by
    filter_upwards [continuous_sin.continuousAt.eventually_ne hx] with y hy
    have hu : 0 < 1+cos y := by nlinarith [sin_sq_add_cos_sq y,sq_pos_of_ne_zero hy]
    rw [← log_exp (Taub.offset y),(Taub.half_angle hy).1,
      log_div (abs_pos.mpr hy).ne' hu.ne',log_abs]
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! hs.sub hc using 1
  field_simp
  linarith only [sin_sq_add_cos_sq x]

theorem displacement (hd : 0 < δ) (h : ∀ z ∈ uIcc x y, δ ≤ |sin z|) :
    |Taub.offset y-Taub.offset x| ≤ |y-x|/δ := by
  obtain ⟨z,hz,hf⟩ := Pulse.mean (t := x) (u := y) (g := fun z => 1/sin z)
    (fun v hv => d_offset (abs_pos.mp (hd.trans_le (h v hv))))
  rw [hf,abs_mul,abs_div,abs_one,mul_one_div]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hd (h z hz)

structure Travel (a : Train) (i : ℕ) (γ : ℝ → ℝ) (δ : ℝ) : Prop where
  positive : 0 < δ
  stays : ∀ t ∈ zone a i, δ ≤ |sin (γ t)|
  motion : ContinuousOn γ (zone a i)
  causal : ∀ t ∈ zone a i, ∀ u ∈ zone a i, t ≤ u → |γ u-γ t| ≤ epoch a.o u-epoch a.o t

namespace Travel
variable (h : Travel a i γ δ)
include h

theorem off (ht : t ∈ zone a i) : sin (γ t) ≠ 0 := abs_pos.mp (h.positive.trans_le (h.stays t ht))

theorem shifts (ht : t ∈ zone a i) (hu : u ∈ zone a i) (he : t ≤ u) :
    |Taub.offset (γ u)-Taub.offset (γ t)| ≤ (epoch a.o u-epoch a.o t)/δ := by
  have hs : uIcc t u ⊆ zone a i := uIcc_subset_Icc ht hu
  refine (displacement h.positive ?_).trans (div_le_div_of_nonneg_right
    (h.causal _ ht _ hu he) h.positive.le)
  intro z hz
  obtain ⟨v,hv,rfl⟩ := intermediate_value_uIcc (h.motion.mono hs) hz
  exact h.stays v (hs hv)

omit h in
theorem optical (ht : t ∈ zone a i) (hu : u ∈ zone a i) (he : t ≤ u)
    (hi : Band a i) :
    epoch a.o u-epoch a.o t ≤ 2*Surge.small a i*
      (dir a i*a.o.s u-dir a i*a.o.s t) := by
  rw [mul_sub]
  apply deriv_compare (f := epoch a.o)
    (g := fun x => 2*Surge.small a i*(dir a i*a.o.s x)) he
  intro v hv
  have hs := hi.between (Icc_subset_Icc ht.1 hu.2 hv)
  refine ⟨_,_,depoch hs.active,
    (((a.o.flow _ hs.active).hs.const_mul (dir a i)).const_mul _),?_⟩
  rw [hs.sign]
  exact hs.short

end Travel

end
end Tidal.Transits
