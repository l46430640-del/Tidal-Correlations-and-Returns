import Tidal.Plateau.Clocks
import Tidal.Dial.Still

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics Spectral Instant
open scoped Classical Matrix
open Liouville Particle.Sky Tilt Cost
open Tidal.Precision

variable {A C x c : ℝ} {b : Logbook A C x} {s : Scale ℕ}

namespace Logbook.Zoom

private theorem units {o : Orbit} {t θ : ℝ} (v : Velocity) (ht : o.a ≤ t) :
    Optics.power (Boost.rest (pose o t θ) (lapse o t θ) v) * Duration.lower o t ^ 2 =
      Optics.power (Optics.turn v (Tides.A (pose o t θ))) / (16*cone (o.s t) θ^2) := by
  have hd := Duration.lower_pos ht
  have hr := cone_pos (o.s t) θ
  have he : (2*lapse o t θ)^2 = 4*Duration.lower o t*cone (o.s t) θ := by
    simp only [lapse,mul_pow,sq_sqrt (o.φpos ht).le,root_sq,Duration.lower]
    ring
  have h : Boost.rest (pose o t θ) (lapse o t θ) v =
      Spectral.factor (pose o t θ) (lapse o t θ) • Optics.turn v (Tides.A (pose o t θ)) := by
    rw [Boost.rest,physical_eq (pose_valid ht θ),Matrix.mul_smul,Matrix.smul_mul]
    rfl
  rw [h,power_smul,factor_norm (pose_valid ht θ),he]
  field_simp
  ring

/-- Both the relative radius and the unscaled power have at most
logarithmic cost on the slow branch, throughout the observation. -/
theorem quiet (r : b.Zoom s) {f : ℕ → ℝ} (hf : ∀ i, f i ∈ b.band i)
    (h : ¬moving b.a.o c (b.θ 0) b.start) :
    ∀ᶠ i in s.u, let M := b.tide (f i)
      0 < radius M ∧ |log (radius M)| ≤ s.height i ∧
      0 < Optics.power M * Duration.lower b.a.o (f i)^2 ∧
      |log (Optics.power M * Duration.lower b.a.o (f i)^2)| ≤ s.height i := by
  let M i := b.tide (f i)
  have v := r.visit_at hf
  obtain ⟨X,h',z,n,p,m,l⟩ := v.read b.particle
  change View s (fun _ => b.a) b.j X f (b.θ ∘ f) h' z at p
  change Sample s (here b f) n X.H 0 X.P h' z at m
  have hd : Rest.Depth s b.θ f b.d :=
    ⟨b.clear,.of_forall fun i => ((b.track.full _).speed _ (b.within_arc (hf i))).1⟩
  have hv := (Rest.exceptional b.track.tail b.geodesic h).slow l hd l.initial
  obtain ⟨u,y,w,hx,hm⟩ := fit r hf p m
  have hh := (hv.matrix.mul hm).mul hv.matrix.transpose
  rw [one_mul,Matrix.transpose_one,mul_one] at hh
  have hP := Dial.diagonal hh
  obtain ⟨d,hd',hd₁,hd₂,hd₃,_⟩ := hx.band
  have hpos := add_pos (add_pos (hd'.trans_le hd₁) (hd'.trans_le hd₂)) (hd'.trans_le hd₃)
  obtain ⟨ht,_,hI,_⟩ := read_coeff p m
  obtain ⟨k,hk,hk',h₁⟩ := ht.norm
  have hk₀ : 0 < k := hk'.lt_of_ne fun h => (ns_pos.mpr hI).ne' (by rw [← h₁,← h]; ring)
  have hz := p.from_zone (.of_forall fun i => b.in_zone (hf i))
  obtain ⟨j,hj,hc⟩ := cone_value (o := b.a.o) (t := f) (θ := b.θ ∘ f)
    hz m.rz b.clear hd.2
  have hi : Read s (fun i => Optics.power (M i)*Duration.lower b.a.o (f i)^2)
      ((ns u+ns y+ns w)/(16*j^2)) := by
    refine (hP.div ((Read.ofNat s 16).mul (hc.pow 2)) (by positivity)).congr ?_
    filter_upwards [v.starts] with i hi using (units _ hi.active).symm
  have hi' := logarithm (div_pos hpos (by positivity)) hi
  have ha : Read s (fun i => Precision.contrast (M i)) (2*k/(ns u+ns y+ns w)) := by
    refine (((Read.two s).mul hk).div hP hpos.ne').congr ?_
    filter_upwards [m.valid,hv.unit,v.light b.particle] with i h₁ h₂ h₃ using
      (reduced h₁ h₃ h₂).symm
  have hr : ∀ᶠ i in s.u, 0 < Optics.power (M i) :=
    hi'.mono fun _ h => pos_of_mul_pos_left h.1 (sq_nonneg _)
  obtain ⟨a,ha'⟩ := bounded ha (f := fun i => radius (M i))
    (hr.mono fun _ h => by
      rw [abs_of_nonneg (bounds h).1]
      exact (bounds h).2.2.1)
  have h₂ := ha.half.le ha' (hr.mono fun _ h => (bounds h).2.1)
  filter_upwards [logarithm ((half_pos (div_pos (mul_pos two_pos hk₀) hpos)).trans_le h₂) ha',
    hi'] with _ a b using ⟨a.1,a.2,b⟩

end Logbook.Zoom

/-- The two distances on a slow launch at the actual sampling time. -/
def Quiet (M : Mat) (T φ H : ℝ) :=
  0 < radius M ∧ |log (radius M)| ≤ H ∧
  0 < clearance M ∧ |log (clearance M) - (4*T-log φ)| ≤ H

theorem Logbook.quiet_band (h : ¬moving b.a.o c (b.θ 0) b.start) :
    ∃ K > 0, ∀ᶠ i in atTop, ∀ t ∈ b.band i,
      Quiet (b.tide t) (b.area i) (b.a.o.φ t) (K*log (b.area i)) := by
  let _ : ∀ i, Nonempty (b.band i) := fun i => ⟨⟨_,b.last_in i⟩⟩
  obtain ⟨K,hK,hk⟩ := b.uniform (P := fun i => b.band i)
    (R := fun i t H => Quiet (b.tide t) (b.area i) (b.a.o.φ t) H)
    (fun _ _ _ _ hh he => ⟨he.1,he.2.1.trans hh,he.2.2.1,he.2.2.2.trans hh⟩) (by
      intro s r p
      let f := fun i => (p i).1
      have hf : ∀ i, f i ∈ b.band i := fun i => (p i).2
      filter_upwards [r.quiet hf h,r.close_time hf,r.area_close] with i hi ht hu
      obtain ⟨hd,h₁,hp,h₂⟩ := hi
      have ha := active (b.within_arc (hf i))
      have hl := Duration.lower_pos ha
      have hw : 0 < weight (b.tide (f i)) := sqrt_pos.mpr (pos_of_mul_pos_left hp (sq_nonneg _))
      have hh := (abs_nonneg _).trans h₁
      refine ⟨hd,by linarith only [h₁,hh],mul_pos hd hw,?_⟩
      change |log (clearance (b.tide (f i)))-(4*b.area i-log (b.a.o.φ (f i)))| ≤ _
      rw [← square,log_mul (by positivity) (by positivity),log_pow,log_pow] at h₂
      rw [clearance,log_mul hd.ne' hw.ne']
      have he := Duration.log_lower ha
      rw [abs_le] at h₁ h₂ ht hu ⊢
      push_cast at h₂
      constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,ht.1,ht.2,hu.1,hu.2,he,hh])
  exact ⟨K,hK,hk.mono fun _ hi _ ht => hi ⟨_,ht⟩⟩

end
end Tidal.Letter
