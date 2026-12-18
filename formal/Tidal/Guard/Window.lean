import Tidal.Guard.Modes

open Set Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tides Spectral Optics
open scoped Matrix Classical
open Tidal.Precision

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H P h z q k a b : s.K}
  {v : ι → Velocity} {ℓ : ι → ℝ} {low : Bool}

theorem calibrated (m : Sample s r n H 0 P h z) (e : Sweep H P q k a b)
    (p : (∃ σ, Fast s v σ) ∨ Rest.Slow s v) (hz : z ≠ 0) (hq : q < 2)
    (he : (point H P h z).re = Pencil.center a b (mate low a b)) :
    ∀ᶠ i in s.u, Moments (screen r ℓ v i) := by
  obtain ⟨_,_,_,hx,h⟩ := modes m e hz hq (options low a b) he
  have h₀ : ∀ᶠ i in s.u, Moments (turn (v i) (A (r i))) := by
    rcases p with ⟨σ,hp⟩|hp
    · filter_upwards [hp.timelike,beam hp h hx] with i hv hi using transfer_beam hv hi
    have hh := (hp.matrix.mul h).mul hp.matrix.transpose
    rw [one_mul,Matrix.transpose_one,mul_one] at hh
    exact diagonal_bound hh hx
  filter_upwards [m.valid,h₀] with i hr hi
  rw [screen,Boost.rest,physical_eq hr,Matrix.mul_smul,Matrix.smul_mul]
  exact hi.scale _

variable {b₀ : Train} {p : ℝ → Plane} {C : ℝ} {j : ι → ℕ} {t : ι → ℝ}

theorem window (r : Visit s b₀ j t C)
    (he : ∀ᶠ i in s.u, event (sampleAt b₀ p (t i)))
    (hb : ∀ᶠ i in s.u, 1/2 < b₀.r (j i))
    (w : ∀ H, Local s b₀.o t H → (∃ σ, Fast s v σ) ∨ Rest.Slow s v)
    (ℓ : ι → ℝ) :
    ∀ᶠ i in s.u, Moments (screen (fun i => sampleAt b₀ p (t i)) ℓ v i) := by
  obtain ⟨low,hc⟩ : ∃ low : Bool, ∀ᶠ i in s.u, cut low (sampleAt b₀ p (t i)) := by
    rcases s.u.em (fun i => passage (sampleAt b₀ p (t i))) with hp|hp
    · exact ⟨true,hp⟩
    exact ⟨false,(he.and hp).mono fun _ hi => hi.1.resolve_left hi.2⟩
  obtain ⟨x,h,z,n,hv,hm,hr⟩ := r.read p
  have hp := w _ hr
  have hu : ∀ᶠ i in s.u, (v i).unit :=
    hp.elim (fun ⟨_,h⟩ => h.timelike) Rest.Slow.unit
  obtain ⟨hz,hy,_⟩ := Visit.calibrate hv hu low hc
  have hq := hv.decision.mpr (((Read.one s).half.le hv.r
    (hb.mono fun _ hi => hi.le)).lt_of_ne hv.branch.symm)
  exact calibrated hm hv.sweep hp hz hq hy

end
end Tidal.Guard
