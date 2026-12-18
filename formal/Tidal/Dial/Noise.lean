import Tidal.Dial.Calibration

open Set Filter Topology Real
namespace Tidal.Dial
noncomputable section
open scoped Matrix Classical
open Tides Spectral Optics Residue Tidal.Frame Particle

/-! Conjugating the error back to the area frame costs the square of the
Lorentz factor. The physical units supply four times the squared lapse,
so the net multiplier is 4 R² times a square with a finite residue. -/

open Turn Shadow Liouville Particle.Sky Instant
open scoped Matrix.Norms.Frobenius

variable {ι : Type} {s : Scale ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {v : ι → Velocity} {c : ι → ℂ} {M N : ι → Mat} {σ : s.K}

theorem unboost {v' : Velocity} (hv : v'.unit) {c' : ℂ} (hc : c' ≠ 0) (N : Mat) :
    c' • turn v' (Precision.pull v' c' N) = N := by
  rw [turn,Precision.pull,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    mul_inv_cancel₀ hc,one_smul,← mul_assoc,← mul_assoc,
    mul_eq_one_comm.mp (Boost.orthogonal hv),one_mul,mul_assoc,
    mul_eq_one_comm.mp (Boost.orthogonal hv),mul_one]

theorem pull (hb : Optics.Fast s v σ)
    (hc : ∀ᶠ i in s.u, c i ≠ 0)
    (hn : Read s (fun i => (v i).G^2/‖c i‖*Optics.weight (report c v M i-N i)) 0)
    {X} (hm : MRead s M X) :
    MRead s (fun i => Precision.pull (v i) (c i) (N i)) X := by
  let E (i : ι) := ((↑(Optics.amp (v i))^2*c i:ℂ)⁻¹) • (report c v M i - N i)
  have hz : MRead s E 0 := by
    apply Precision.vanish
    refine hn.congr ?_
    filter_upwards [hb.timelike,hc] with i hv hi
    have hp := hv.1
    have hh := norm_pos_iff.mpr hi
    unfold E
    rw [Precision.frobenius,Precision.frobenius,norm_smul,norm_inv,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Optics.amp,abs_of_pos (by positivity)]
    field_simp
  have hh := hm.sub ((hb.matrix.transpose.mul hz).mul hb.matrix)
  rw [mul_zero,zero_mul,sub_zero] at hh
  refine hh.congr ?_
  filter_upwards [hb.timelike,hc] with i hv hi
  unfold E
  rw [report,← Precision.error_identity hv hi,sub_sub_cancel]

open Tidal.Data

def error (b : Train) (a : Mark) (p : ℝ → Plane) (t : ℝ) (N : Mat) :=
  b.o.R t ^ 2 * Optics.weight (imageAt b a p t - N)

theorem cost {t : ℝ} (ht : b.o.a ≤ t) (N : Mat) :
    let r := sampleAt b p t
    let c := Spectral.factor r (lapse b.o t (p t 0))
    let v := Particle.velocity b.o a p t
    v.G^2/‖c‖*Optics.weight (c • turn v (A r)-N) =
      4*packet b.o a p t^2*error b a p t N := by
  intro r c v
  have hr : r.valid := pose_valid ht _
  have he : imageAt b a p t = c • turn v (A r) := by
    change Boost.rest r _ v = _
    rw [Boost.rest,physical_eq hr,Matrix.mul_smul,Matrix.smul_mul]
    rfl
  have hv : v.G = packet b.o a p t/base b.o t (p t 0) := rfl
  have hl : lapse b.o t (p t 0) = b.o.R t * base b.o t (p t 0) := by
    rw [lapse,Frame.base]; ring
  have h₀ := base_pos ht (p t 0)
  have h₁ := b.o.rpos ht
  rw [error,he,hv,show ‖c‖ = _ from factor_norm hr _,hl]
  field_simp
  ring

open Pulse

variable {C δ : ℝ} {t u : ι → ℝ} {j : ι → ℕ}
  {X : Core s.K} {n h z : s.K}

theorem predict (w : Traveller b.o a p C) (r : Visit s b j t C)
    (g : View s (fun _ => b) j X t (fun i => p (t i) 0) h z)
    (m : Sample s (fun i => sampleAt b p (t i)) n X.H 0 X.P h z)
    (l : Local s b.o t X.H) (hz : z ≠ 0)
    (hl : ns (side X.H X.P h z X.β) ≤ ns (leading X.H X.P h z X.α X.β))
    (hr : ns (leading X.H X.P h z X.α X.β) ≤ ns (side X.H X.P h z X.α))
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|)
    (hu : ∀ᶠ i in s.u, crest b (j i) ≤ u i)
    (hn : Read s (fun i => error b a p (t i) (N i)) 0) :
    Read s (fun i => q (N i)) X.q ∧
    Read s (fun i => clock (N i)/remaining b.o a p (t i)-1) 0 ∧
    Read s (fun i => clock (N i)/(elapsed b.o a p (u i)-elapsed b.o a p (t i))-1) 0 ∧
    ∀ᶠ i in s.u, fast (N i) := by
  let v i := Particle.velocity b.o a p (t i)
  let c i := Spectral.factor (sampleAt b p (t i)) (lapse b.o (t i) (p (t i) 0))
  let M i := Precision.pull (v i) (c i) (N i)
  obtain ⟨_,hb⟩ := w.boost l l.initial
  obtain ⟨_,_,he⟩ := w.energy l l.initial
  have hc : ∀ᶠ i in s.u, c i ≠ 0 :=
    (m.valid.and (r.light p)).mono fun _ hi => factor_ne hi.1 hi.2
  have hN : report c v M =ᶠ[s.u] N :=
    (hb.timelike.and hc).mono fun i hi => unboost hi.1 hi.2 _
  have hh := ((Read.four s).mul (he.pow 2)).mul hn
  rw [mul_zero] at hh
  have hm {Z} (hZ : MRead s (fun i => A (sampleAt b p (t i))) Z) : MRead s M Z :=
    pull hb hc (N := N)
      (hh.congr (r.starts.mono fun i hi => (cost (a := a) (p := p) hi.active (N i)).symm)) hZ
  obtain ⟨hp,hq,hc',hf⟩ := calibrate g.sweep m hb (r.light p) l.sound hz (M := M) hm hl hr
  have hq' : Read s (fun i => q (N i)) X.q :=
    hq.congr (hN.mono fun _ h' => congrArg q h')
  have ht : Read s (fun i => clock (N i)*standard b.o a p (t i)) (model n X.H X.P h) :=
    hc'.congr (hN.mono fun _ h' => congrArg (fun R => clock R*_) h')
  have h₀ := time_left w l m.rn m.rP m.rh hd hs
  refine ⟨hq',Instant.ratio hp ht h₀,Instant.ratio hp ht (interval w l hd hs (r.delay hu) h₀),?_⟩
  exact (hN.and hf).mono fun i h => h.1 ▸ h.2

end
end Tidal.Dial
