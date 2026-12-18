import Tidal.Precision.Pull

open Set Filter Topology Real
namespace Tidal.Precision
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b σ : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}
variable {M N : ι → Mat} {X : Three (Z s.K)} {δ : ι → ℝ} {c : ι → ℂ}

theorem back_error (h : MRead s M X) (p : Fast s v σ)
    (hc : ∀ᶠ i in s.u, c i ≠ 0)
    (hd : Read s (fun i => δ i / Optics.amp (v i)^4) 0)
    (hn : ∀ᶠ i in s.u, Optics.weight (c i • turn (v i) (M i) - N i) ≤
      δ i * Optics.weight (c i • turn (v i) (M i))) :
    MRead s (fun i => pull (v i) (c i) (N i)) X := by
  let E (i : ι) := ((↑(Optics.amp (v i))^2*c i:ℂ)⁻¹) • (c i • turn (v i) (M i) - N i)
  have hz : MRead s E 0 := by
    apply negligible (p.reduce h) hd
    filter_upwards [p.timelike,hc,hn] with i hv hi he using bound hv hi he
  have hh := h.sub ((p.matrix.transpose.mul hz).mul p.matrix)
  rw [mul_zero,zero_mul,sub_zero] at hh
  refine hh.congr ?_
  filter_upwards [p.timelike,hc] with i hv hi
  unfold E
  rw [← error_identity hv hi,sub_sub_cancel]

theorem stable (h : MRead s M X) (p : Fast s v σ)
    (hx : Matrix.trace (X^2) ≠ 0)
    (hc : ∀ᶠ i in s.u, c i ≠ 0)
    (hd : Read s (fun i => δ i / Optics.amp (v i)^4) 0)
    (hn : ∀ᶠ i in s.u, Optics.weight (c i • turn (v i) (M i) - N i) ≤
      δ i * Optics.weight (c i • turn (v i) (M i))) :
    (∀ᶠ i in s.u, invariant (N i) ≠ 0) ∧
      Read s (fun i => ‖special (N i)-special (c i • turn (v i) (M i))‖) 0 := by
  obtain ⟨hi,he⟩ := special_read (back_error h p hc hd hn) hx
  constructor
  · filter_upwards [hi,p.timelike,hc] with i hh hv hu using ((unroll hv hu _).2.mp hh)
  have hh := he.sub (special_read h hx).2
  rw [sub_self] at hh
  apply zero_norm
  refine hh.congr ?_
  filter_upwards [p.timelike,hc] with i hv hu
  rw [(unroll hv hu _).1,Tides.units hu,turn,Tides.change (Boost.orthogonal hv)]

theorem regular (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (h : MRead s (fun i => A (r i)) X) : Matrix.trace (X^2) ≠ 0 := by
  obtain ⟨hi,_,_,_,hn⟩ := m.tide e (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  have ht := ((CRead.ofNat s 2).mul hi).congr (G := fun i => Matrix.trace (A (r i)*A (r i)))
    (.of_forall fun i => (show Matrix.trace (A (r i)*A (r i)) = 2*quad (data (r i)) from by
      rw [← sq,A,(invariants _ (Tides.trace _)).1]; rfl).symm)
  rw [sq,← ht.only (trace_read (h.mul h))]
  exact mul_ne_zero two_ne_zero hn

end
end Tidal.Precision
