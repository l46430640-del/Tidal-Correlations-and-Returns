import Tidal.Instant.Prediction

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! Test the observer at launch. The condition is automatic
outside zero Killing momentum and holds almost surely even on
that slice of the phase space. -/

open MeasureTheory

def moving (o : Orbit) (c x : ℝ) (v : Velocity) :=
  let a := given o c x v
  a.m ≠ 0 ∨ a.k ≠ 0 ∨ endpoint o a ![x,transverse o 0 x v] 1 ≠ 0

variable {o : Orbit} {C c x m k : ℝ} {v : ℝ → Velocity} {θ : ℝ → ℝ}

theorem moving_of (ht : o.a = 0) (c m k : ℝ) (y : Plane) :
    moving o c (y 0) (frameAt o (Particle.mark o c m k) 0 (y 0) (y 1)) ↔
      m ≠ 0 ∨ k ≠ 0 ∨ endpoint o (Particle.mark o c m k) y 1 ≠ 0 := by
  let a := Particle.mark o c m k
  let w := frameAt o a 0 (y 0) (y 1)
  have hy : ![y 0,transverse o 0 (y 0) w] = y := by
    ext i
    fin_cases i
    · rfl
    exact mul_div_cancel₀ _ (base_pos ht.le _).ne'
  have hf : first o 0 (y 0) w = m := mul_div_cancel₀ _ (U_pos ..).ne'
  have hg : given o c (y 0) w = a := by
    unfold given Particle.second
    rw [hf]
    have he : V o 0 (y 0)*w.y = k-shear o c 0 (y 0)*m := by
      simp only [w,a,frameAt,mul_div_cancel₀ _ (V_pos ht.le _).ne',Sky.L,shear_eq]
      rfl
    rw [he,sub_add_cancel]
  change moving o c (y 0) w ↔ _
  simp only [moving,hg,hy]
  rfl

theorem moving_ae (h : Tail o C) (h0 : o.a = 0) (c m k : ℝ) :
    ∀ᵐ y : Plane ∂volume, moving o c (y 0) (frameAt o (Particle.mark o c m k) 0 (y 0) (y 1)) :=
  (generic h h0 (Particle.mark o c m k)).mono fun y hy =>
    (moving_of h0 c m k y).mpr (.inr (.inr hy.1))

def momentum (o : Orbit) (c : ℝ) (θ : ℝ → ℝ) (v : ℝ → Velocity) :=
  given o c (θ 0) (v 0)

def replica (o : Orbit) (c : ℝ) (θ : ℝ → ℝ) (v : ℝ → Velocity) :=
  Particle.velocity o (momentum o c θ v) (Particle.reduce o θ v)

theorem represent (h : Tail o C) (hv : Geodesic o θ v) (hm : moving o c (θ 0) (v 0)) :
    Traveller o (momentum o c θ v) (Particle.reduce o θ v) C := by
  obtain ⟨q,hq⟩ := arrives h (hv.flight c)
  refine ⟨h,hv.flight c,Uniqueness.polynomial h (hv.flight c) hq ?_⟩
  have he : endpoint o (momentum o c θ v) (Particle.reduce o θ v 0) = q := by
    exact (hq.tends.congr' ((eventually_ge_atTop 0).mono fun _ hi =>
      (hv.flight c).eq hi)).limUnder_eq
  rw [← he]
  exact hm

theorem exact_replica (hv : Geodesic o θ v) (c : ℝ) :
    proper o θ (replica o c θ v) = proper o θ v := by
  have hf : (fun s => Particle.rate o θ (replica o c θ v) (max 0 s)) =
      fun s => Particle.rate o θ v (max 0 s) := by
    funext s
    have he : replica o c θ v (max 0 s) = v (max 0 s) := (hv.representation c (le_max_left ..)).symm
    simp only [Particle.rate,he]
  funext t
  unfold proper primitive
  exact congrArg (fun f : ℝ → ℝ => ∫ s in (0:ℝ)..t, f s) hf

variable {ι : Type} {l : Filter ι} {t u T f g : ι → ℝ}

theorem Accurate.congr (h : Accurate l T f) (he : f =ᶠ[l] g) : Accurate l T g := by
  obtain ⟨d,hd,ha⟩ := h
  exact ⟨d,hd,(ha.and he).mono fun _ hi => hi.2 ▸ hi.1⟩

theorem image_eq (hv : Geodesic o θ v) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrix o θ (replica o c θ v) t = matrix o θ v t :=
  congrArg (Boost.rest _ _) (hv.representation c ht).symm

theorem Predicts.transmit (hv : Geodesic o θ v) (ht : ∀ᶠ i in l, 0 ≤ t i)
    (h : Predicts l o θ (replica o c θ v) t u) : Predicts l o θ v t u := by
  have he := exact_replica hv c
  refine ⟨(ht.and h.1).mono fun i h => (image_eq hv c h.1) ▸ h.2, h.2.1.congr ?_, h.2.2.congr ?_⟩
  all_goals
    filter_upwards [ht] with i hi
    simp only [image_eq hv c hi,Duration.left,Duration.stop,he]

end
end Tidal.Instant
