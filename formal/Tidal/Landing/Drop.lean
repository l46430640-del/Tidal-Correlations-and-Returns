import Tidal.Landing.Size

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Landing
noncomputable section
open scoped NNReal

open Real Turn Shadow Pulse
variable {a : Train} {i : ℕ} {C r κ : ℝ} {j : ℕ → ℕ} {x y : ℕ → ℝ}
open Bounds
variable {s : Bounds.Scale ℕ}

namespace Series
variable (h : Series a j C r)
include h

theorem fast (hp : ∀ᶠ l in atTop, Cuts a κ (j l) (x l) (y l)) :
    ∀ᶠ l in atTop, log (a.o.φ (y l)) ≤ -(1/(4*r)) * clock a.o κ (y l) / 4 := by
  have hr := h.pos
  have hs := h.short
  let K := 1/(4*r)
  have hk : 0 < K := by unfold K; positivity
  have hn := h.density (hp.mono fun _ hl => hl.first)
  have he := ((hn.const_mul 2).sub (h.return_energy.const_mul 2)).add
    (((hn.div_const 4).add h.return_speed).const_mul K)
  have hc : 2*r - 2*(((1-r)^2+r^2)/(2*r)) + K*(r/4+(1-r)) < 0 := by
    unfold K
    field_simp
    linarith
  filter_upwards [hp,he.eventually_lt_const hc] with l hl hu
  apply hl.suppression (h.late.h_le _) hk
  have hv := a.vpos (j l)
  field_simp at hu
  linarith only [hu]

theorem depth (hp : ∀ᶠ l in atTop, Cuts a κ (j l) (x l) (y l)) :
    ∀ᶠ l in atTop, twist a.o (y l) ≤ -(1/(64*r)) * clock a.o κ (y l) := by
  have hl := hp.mono fun _ hm => hm.last
  have hr := h.pos
  have he := (log_upper (κ := κ) (h.reaches hl) (h.lower hl) (h.upper hl)).2
    (1/(64*r)) (by positivity)
  filter_upwards [h.fast hp,he] with l hm hn
  change -log (a.o.n (y l)) ≤ 1/(64*r) * clock a.o κ (y l) at hn
  rw [show 1/(4*r) = 16*(1/(64*r)) by field_simp; norm_num] at hm
  unfold twist
  linarith only [hm,hn]

theorem potential (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (y l)) :
    Bounds.Bounded (scale (h.reaches hp)) (fun l => log (a.o.φ (y l))) := by
  let s := scale (h.reaches hp)
  have hb := (Bounds.Bounded.const s |Flux.logTwist a.o (a.z 0)|).add
    ((Bounds.Bounded.const s 2).mul ((power (h.reaches hp)).pow 2))
  refine hb.mono ?_
  filter_upwards [hp] with l hl
  have hu := ((zeroes a).monotone (Nat.zero_le (j l))).trans hl.mem.1
  have hm := Flux.twist_increment (a.starts 0) hu (L := a.o.T (y l)) (by
    intro u he
    have hw := (a.starts 0).trans he.1
    linarith only [h.late.lapse _ he.1,a.o.hpos hw,
      mul_le_mul_of_nonneg_right (a.o.T_le hw he.2) (a.o.npos hw).le])
  have ht : 0 ≤ a.o.T (a.z 0) := by
    change 0 ≤ a.T 0
    linarith only [(h.late.sizes 0).1]
  have ht' := ht.trans (a.o.T_le (a.starts _) hu)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ |Flux.logTwist a.o (a.z 0)| + 2 * a.o.T (y l)^2)]
  change |Flux.logTwist a.o (y l)| ≤ _
  have ha := abs_sub_le (Flux.logTwist a.o (y l)) (Flux.logTwist a.o (a.z 0)) 0
  rw [sub_zero,sub_zero] at ha
  linarith only [ha,hm,mul_nonneg ht ht']

theorem size (hp : ∀ᶠ l in atTop, OnLeg a κ (j l) (y l)) :
    Bounds.Bounded (scale (h.reaches hp)) (fun l => twist a.o (y l)) := by
  have hn := (log_upper (κ := κ) (h.reaches hp) (h.lower hp) (h.upper hp)).1
  simpa only [div_eq_mul_inv,twist] using
    ((h.potential hp).mul (Bounds.Bounded.const _ (2:ℝ)⁻¹)).sub hn

end Series

end
end Tidal.Landing
