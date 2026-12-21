import Tidal.Transport.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Transport
noncomputable section
open scoped NNReal

open Real Turn Weaver Geometry Quadrature Replica Tidal.Frame
open Particle (Velocity)
open Pilot (Plane)
open scoped ContDiff Classical
variable {s : Model} {r : Reference} {o : Orbit} {κ c θ t x y T : ℝ} {μ q : Plane}

open Liouville Scattering Uniqueness
open FreeFall (track tangentAt)

variable {g : FinalGauge r.o r.offset} {a l : ℝ}

variable {z w : Space} {ξ η : Plane} {i : Fin 2}

open Volterra (Exact Through Trajectory)
open Optical (Travel)

open Volterra (extend)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem superposition {f : E → E} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Volterra.lift (K := unitInterval) f) ∧
    ∀ (v : Trajectory E) t, Volterra.lift f v t = f (v t) := by
  have he : Volterra.paths unitInterval (univ : Set E) = univ := eq_univ_of_forall
    fun _ _ => mem_univ _
  have hh := Volterra.superpose (K := unitInterval) isOpen_univ hf.contDiffOn
  rw [he,contDiffOn_univ] at hh
  exact ⟨hh,fun _ t => Volterra.lift_apply hf.continuous.continuousOn (fun _ => mem_univ _) t⟩

namespace Radial
variable (h : Radial s r) (hw : Travel r.o l)
include h hw

theorem through (hz : residual s z.1.1 z.1.2 ≠ 0) :
    Through (Optical.fraction r.o l id) (fun z t => flow s (r.clock t) z)
      (fun z t => age s z (r.clock t)) (finish s) (duration s) z := by
  obtain ⟨g⟩ := exists_gauge h.zero r.offset
  obtain ⟨S,D,hS,hD,he⟩ := (hw.through g ((h.nonzero hw g z).mpr hz)).1
  let b := fun d : ℝ => d/factor s r
  obtain ⟨hd,hd'⟩ := superposition (smooth_decode s r)
  obtain ⟨hb,hb'⟩ := superposition (show ContDiff ℝ ∞ b from contDiff_id.div_const _)
  have hu := (smooth_encode s r).contDiffAt (x := z)
  refine ⟨_,_,hd.contDiffAt.comp z (hS.comp z hu),hb.contDiffAt.comp z (hD.comp z hu),?_⟩
  filter_upwards [hu.continuousAt.eventually he] with y hy
  have hc (a) := mul_div_cancel_left₀ a (factor_pos s r).ne'
  refine ⟨fun t ht => ?_,fun t ht => ?_,?_,?_⟩
  · change Volterra.lift (decode s r) (S (encode s r y)) _ = _
    rw [hd']
    have hx := hy.1 ht
    rw [Function.comp_apply] at hx
    rw [show S (encode s r y) _ = _ from hx,← h.conjugate ht,decode_encode]
  · change Volterra.lift b (D (encode s r y)) _ = _
    rw [hb']
    have hx := hy.2.1 ht
    rw [Function.comp_apply] at hx
    rw [show D (encode s r y) _ = _ from hx,← h.clock ht]
    exact hc _
  · simp only [Function.comp_apply,hd',hy.2.2.1,← (h.ends hw g y).2,decode_encode]
  simp only [Function.comp_apply,hb',hy.2.2.2,← (h.times hw y).2,b,hc]

theorem jets (n : ℕ) {K : Set (Space × (Fin n → Space))} (hk : IsCompact K)
    (hs : ∀ v ∈ K, residual s v.1.1.1 v.1.1.2 ≠ 0) :
    TendstoUniformlyOn (fun T v => iteratedFDeriv ℝ n (flow s T) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n (finish s) v.1 v.2) atTop K ∧
    TendstoUniformlyOn (fun T v => iteratedFDeriv ℝ n (fun z => age s z T) v.1 v.2)
      (fun v => iteratedFDeriv ℝ n (duration s) v.1 v.2) atTop K := by
  have ht := (Optical.clock h.zero Optical.Travel.identity hw.positive hw.limit).limit
  have ht' {F : Type} [NormedAddCommGroup F] {G : ℝ → Space × (Fin n → Space) → F}
      {M : Space × (Fin n → Space) → F}
      (hu : TendstoUniformlyOn (fun t => G (r.clock t)) M atTop K) :
      TendstoUniformlyOn G M atTop K := by
    intro U hU
    filter_upwards [r.time_late.eventually (hu U hU),eventually_ge_atTop s.A] with T hT hv
    rwa [h.earlier hv] at hT
  constructor
  · apply ht'
    apply Volterra.jets (G := fun y t => flow s (r.clock t) y) ht hk
    intro v hv
    obtain ⟨S,_,hd,_,he⟩ := h.through hw (hs v hv)
    exact ⟨S,hd,he.mono fun _ hy => ⟨hy.1,hy.2.2.1⟩⟩
  apply ht'
  apply Volterra.jets (G := fun y t => age s y (r.clock t)) ht hk
  intro v hv
  obtain ⟨_,D,_,hd,he⟩ := h.through hw (hs v hv)
  exact ⟨D,hd,he.mono fun _ hy => ⟨hy.2.1,hy.2.2.2⟩⟩

end Radial

end
end Tidal.Transport
