import Tidal.Rest.Quiet

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}

def Depth (s : Scale ι) (θ : ℝ → ℝ) (t : ι → ℝ) (δ : ℝ) :=
  0 < δ ∧ ∀ᶠ i in s.u, δ ≤ |sin (θ (t i))|

structure Slow (s : Scale ι) (v : ι → Velocity) : Prop where
  unit : ∀ᶠ i in s.u, (v i).unit
  x : ∀ᶠ i in s.u, (v i).x = 0
  y : ∀ᶠ i in s.u, (v i).y = 0
  b : Read s (fun i => (v i).b) 0
  G : Read s (fun i => (v i).G) 1

namespace Quiet
variable (w : Quiet o θ v) (r : Local s o t H)
include w r

theorem move (hu : Beyond s o t u) :
    Read s (fun i => θ (u i)-θ (t i)) 0 := by
  apply squeezed (horizon r)
  filter_upwards [r.starts,hu] with i hi he using w.drift _ _ (w.zero.ge.trans hi.active) he.1

theorem angle (hu : Beyond s o t u) :
    Read s (fun i => cos (θ (u i))-cos (θ (t i))) 0 := by
  apply squeezed (horizon r)
  filter_upwards [r.starts,hu] with i hi he
  exact (abs_cos_sub_cos_le ..).trans (w.drift _ _ (w.zero.ge.trans hi.active) he.1)

theorem slow (hd : Depth s θ t δ) (hu : Beyond s o t u) :
    Slow s (fun i => v (u i)) := by
  have h₀ := (r.active hu).mono fun _ hi => w.zero.ge.trans hi
  have hv := h₀.mono fun _ hi => w.unit _ hi
  have hm := h₀.mono fun _ hi => w.still _ hi
  have hδ := hd.1
  have hh : Read s (fun i => (v (u i)).b) 0 := by
    have hb := ((Read.four s).mul (horizon r)).div (Read.const s (δ/2))
      (Read.nn (by positivity)).ne'
    rw [mul_zero,zero_div] at hb
    apply squeezed hb
    filter_upwards [r.starts,hu,hm,hd.2,(w.move r hu).abs.lt (Read.const s (δ/2))
      (by rw [abs_zero]; exact Read.nn (by positivity))] with i hi he hx hs hl
    have hy : δ/2 ≤ |sin (θ (u i))| := by
      have hr := (abs_abs_sub_abs_le_abs_sub _ _).trans
        (abs_sin_sub_sin_le (θ (u i)) (θ (t i)))
      linarith only [(abs_le.mp hr).1,hl,hs]
    rw [le_div_iff₀ (by positivity),mul_comm]
    refine ((mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans hx.2.2).trans ?_
    unfold Tidal.Data.budget reach
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [o.T_le hi.active he.1])) two_pos.le) (by norm_num)
  refine ⟨hv,hm.mono fun _ h => h.1,hm.mono fun _ h => h.2.1,hh,?_⟩
  have hg : Read s (fun i => (v (u i)).G^2) 1 := by
    have he := (Read.one s).add (hh.pow 2)
    norm_num at he
    refine he.congr ?_
    filter_upwards [hv,hm] with i hi he
    rw [hi.2,he.1,he.2.1]
    ring
  obtain ⟨z,hz,he⟩ := hg.of_square
  have hn := hz.nonneg (hv.mono fun _ hi => hi.1.le)
  exact (sq_eq_one_iff.mp he).resolve_right (ne_of_gt ((neg_lt_zero.mpr one_pos).trans_le hn)) ▸ hz

end Quiet

end
end Tidal.Rest
