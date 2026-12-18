import Tidal.Rest.Buffer

open Set Filter Topology Real
namespace Tidal.Rest
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data Instant

/-! Everything from the first subsequent turn onwards is
exponentially small in the natural units of the initial event. -/

theorem lapse_identity {o : Orbit} {t : ℝ} (_ht : o.a ≤ t) (θ : ℝ) :
    lapse o t θ^2 = o.R t*both o t θ := by
  unfold both lapse Frame.base
  ring

variable {ι : Type} {s : Scale ι} {o : Orbit} {θ : ℝ → ℝ} {v : ℝ → Velocity}
  {t u : ι → ℝ} {δ : ℝ} {H P h : s.K}

theorem fading (r : Local s o t H) (hd : Depth s θ t δ) :
    Read s (fun i => light o (edge s (fun _ => o) t i)/lapse o (t i) (θ (t i))^2) 0 := by
  let z := edge s (fun _ => o) t
  let p (x : ℝ) : Plane := ![θ x,0]
  have he := (far_beam (p := p) r (by simp : |(1:ℝ)| = 1) hd.1 hd.2).add
    (far_beam (p := p) r (by simp : |(-1:ℝ)| = 1) hd.1 hd.2)
  rw [zero_add] at he
  apply squeezed he
  filter_upwards [r.starts] with i hi
  have ht := hi.active
  have hu : t i ≤ z i := hi.next.le
  have hb := both_pos ht (θ (t i))
  change |light o (z i)/lapse o (t i) (θ (t i))^2| ≤
    beam o 1 (z i)/both o (t i) (θ (t i))+beam o (-1) (z i)/both o (t i) (θ (t i))
  rw [lapse_identity ht,abs_of_pos (div_pos (light_pos (ht.trans hu)) (mul_pos (o.rpos ht) hb)),
    ← add_div,div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ hb.le
  rw [div_le_iff₀ (o.rpos ht),light,profile,profile,← mul_add,mul_comm _ (o.R _)]
  exact mul_le_mul_of_nonneg_right (o.R_le ht hu) (add_pos (beam_pos ..) (beam_pos ..)).le

theorem remote (w : Clock o θ v) (r : Local s o t H) (hd : Depth s θ t δ)
    (hu : ∀ᶠ i in s.u, edge s (fun _ => o) t i ≤ u i) :
    Read s (fun i => Duration.left o θ v (u i)/lapse o (t i) (θ (t i))) 0 := by
  let z := edge s (fun _ => o) t
  have hh : Read s (fun i => √(light o (z i))/lapse o (t i) (θ (t i))) 0 := by
    apply Read.sq_zero
    refine (fading r hd).congr ?_
    filter_upwards [r.active r.terminal] with i hi
    rw [div_pow,sq_sqrt (light_pos hi).le]
  have he := ((Read.const s (8/3)).mul hh).div (r.energy r.terminal) r.pos.ne'
  rw [mul_zero,zero_div] at he
  apply squeezed he
  filter_upwards [r.starts,hu] with i hi hx
  have ht := w.zero.ge.trans hi.active
  have hz : 0 ≤ z i := ht.trans hi.next.le
  rw [abs_of_pos (div_pos (w.limit (hz.trans hx)).1 (lapse_pos hi.active _))]
  refine (div_le_div_of_nonneg_right
    ((w.order.antitoneOn hz (hz.trans hx) hx).trans (w.limit hz).2) (lapse_pos hi.active _).le).trans ?_
  apply le_of_eq
  unfold ceiling z; ring

end
end Tidal.Rest
