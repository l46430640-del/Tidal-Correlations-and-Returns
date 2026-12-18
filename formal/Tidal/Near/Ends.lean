import Tidal.Near.Side

open Set Filter Topology Real
namespace Tidal.Zoom
noncomputable section
open Turn Tidal.Frame Tidal.Taub
open scoped Classical NNReal ContDiff
open Pulse Shadow Tides Residue

namespace Side

variable (σ : Side) {ι : Type} {u : Ultrafilter ι} {l : Filter ι}
  {a : ι → Train} {j : ι → ℕ} {θ : ι → ℝ} {C δ : ℝ}

theorem signed {b : Train} {k : ℕ} {t : ℝ} (p : Passage b k t C) :
    |b.o.s (σ.center b k)| = width b k ∧
      σ.finalTilt b k * b.o.s (σ.center b k) = |b.o.s (σ.center b k)| := by
  have h : coordinate b k (σ.center b k) = σ.sign*width b k := (p.edge σ.cases_sign).2
  rw [← abs_coordinate b k,finalTilt,mul_assoc,← coordinate,h]
  rcases σ.cases_sign with he|he <;> simp [he,abs_of_pos p.pos]

theorem angular (hp : Tendsto (prev a j) u atTop) (hd : 0 < δ)
    (ha : ∀ᶠ i in u, δ ≤ |sin (θ i)|) (hw : ∀ᶠ i in u, Passage (a i) (j i) (θ i) C) :
    let t := fun i => σ.center (a i) (j i)
    Read (slow hp) (fun i => tilt ((a i).o.s (t i)) (θ i) - σ.finalTilt (a i) (j i)) 0 ∧
    Read (slow hp) (fun i => spin ((a i).o.s (t i)) (θ i)) 0 := by
  let s := slow hp
  let t := fun i => σ.center (a i) (j i)
  have hg := tiny (s := s) (f := fun i => |(a i).o.s (t i)|)
    (by norm_num : (0:ℝ)<1/2) (hw.mono fun i hi => by
      rw [show |(a i).o.s (t i)| = _ from (σ.signed hi).1]; unfold width; change
        1/2*log (prev a j i)^2 ≤ log (prev a j i)^2/2; linarith)
  have hf := ((Read.two s).mul hg).div (Read.const s δ) (Read.nn hd).ne'
  rw [mul_zero,zero_div] at hf
  have hh : Read s (fun i => tilt ((a i).o.s (t i)) (θ i) - σ.finalTilt (a i) (j i)) 0 := by
    refine squeezed hf ?_
    filter_upwards [hw,ha] with i h₁ h₂
    rw [le_div_iff₀' hd]
    exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans (rim (σ.side ..) (σ.signed h₁).2)
  refine ⟨hh,Read.sq_zero ?_⟩
  obtain ⟨v,hv⟩ := of_bound s (f := fun i => tilt ((a i).o.s (t i)) (θ i) +
    σ.finalTilt (a i) (j i)) (a := 2) (.of_forall fun i => by
      refine (abs_add_le ..).trans ?_
      rcases σ.side (a i) (j i) with h|h <;> simp [h] <;>
        linarith only [tilt_le ((a i).o.s (t i)) (θ i)])
  have he := (hh.mul hv).neg
  rw [zero_mul,neg_zero] at he
  apply he.congr
  apply Eventually.of_forall
  intro i
  have ho : σ.finalTilt (a i) (j i)^2 = 1 := by
    rcases σ.side (a i) (j i) with h|h <;> norm_num [h]
  linarith only [angle_unit ((a i).o.s (t i)) (θ i),ho]

theorem match_ends (hp : Tendsto (prev a j) u atTop) (hd : 0 < δ)
    (ha : ∀ᶠ i in u, δ ≤ |sin (θ i)|) (hw : ∀ᶠ i in u, Passage (a i) (j i) (θ i) C)
    (c : ι → ℝ) :
    Matches (slow hp)
      (fun i => chartAt (a i) (c i) (σ.center (a i) (j i)) (θ i))
      (fun i => σ.endModel (a i) (j i)) := by
  let t := fun i => σ.center (a i) (j i)
  have he := match_window hp (t := t) (hw.mono fun _ hi => (hi.edge σ.cases_sign).1) θ c
  obtain ⟨hh,hz⟩ := σ.angular hp hd ha hw
  have hm : Read (slow hp) (fun i =>
      ‖coords (seed (approx (a i) (j i) (t i) (θ i)))-coords (seed (σ.endModel (a i) (j i)))‖) 0 := by
    apply pi_small
    intro k
    fin_cases k <;> simp [coords,seed,approx,endModel,t]
    all_goals first | exact hh | exact hz | exact Read.zero _
  have hb := he.center.add hm
  rw [zero_add] at hb
  refine ⟨he.active,he.domain,squeezed hb (.of_forall fun i => ?_)⟩
  rw [error,abs_of_nonneg (norm_nonneg _)]
  exact norm_sub_le_norm_sub_add_norm_sub ..

theorem kasner_window (hc : ∀ᶠ i in l, Controlled (a i) C) (hj : ∀ᶠ i in l, 0 < j i)
    (hp : Tendsto (prev a j) l atTop) (hd : 0 < δ) (ha : ∀ᶠ i in l, δ ≤ |sin (θ i)|)
    (c : ι → ℝ) {B : ℝ} (hb : 0 ≤ B) (p : List Dir) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, Near (chartAt (a i) (c i) (σ.center (a i) (j i)) (θ i))
      (σ.endModel (a i) (j i)) B ε p := by
  have h := passages hc hj hp hd ha
  exact ultra fun _ hu => (σ.match_ends (hp.mono_left hu) hd
    (ha.filter_mono hu) (h.filter_mono hu) c).smooth hb p ε hε

end Side

end
end Tidal.Zoom
