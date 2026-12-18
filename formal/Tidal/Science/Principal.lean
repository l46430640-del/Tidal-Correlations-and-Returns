import Tidal.Science.Axes
import Tidal.Precision.Outside

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

open Tides Principal Spectral Precision
open scoped Matrix

private theorem represent {M U : Mat} (h : Tide M) (hu : Uᵀ*U = 1) : Tide (U*M*Uᵀ) := by
  constructor
  · rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,h.sym,Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle,hu,one_mul,h.free]

private theorem physical_tide {r : Frame.Polar} (hr : r.valid) (ℓ : ℝ) :
    Tide (physical r ℓ) := by
  rw [physical_eq hr]
  have ha : (Tides.A r)ᵀ = Tides.A r := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hf : Matrix.trace (Tides.A r) = 0 := by
    simpa [Tides.A,Matrix.trace,Fin.sum_univ_succ,Frame.Sym.entry,add_assoc] using Tides.trace (data r)
  exact ⟨by rw [Matrix.transpose_smul,ha],by rw [Matrix.trace_smul,hf,smul_zero]⟩

variable {A C x : ℝ} {g : Weaver.Metric} {b : Logbook A C x}
namespace Actual
variable (p : Actual g b)
include p

theorem tide (f : Axes b) {t : ℝ} (ht : 0 ≤ t) : Tide (f.matrix g t) := by
  have hv := b.geodesic.unit t ht
  have hr := Gauge.rotation (f.ortho t ht) hv (f.time _ ht)
  dsimp only [Axes.matrix]
  rw [Gauge.rest_change _ _ (f.ortho t ht) hv,p.measurement _ ht]
  have hh : Tide (Gauge.spatial (f.e t) (b.v t) * b.tide t * (Gauge.spatial (f.e t) (b.v t))ᵀ) :=
    represent (represent (physical_tide
    (Frame.pose_valid (b.geodesic.zero.le.trans ht) (b.θ t)) _)
    (Boost.orthogonal hv)) hr.ortho
  constructor
  · rw [RingHom.mapMatrix_apply,← Matrix.transpose_map,hh.sym]
  rw [Gauge.trace,hh.free,map_zero]

theorem simple (f : Axes b) (k : ℕ) :
    let M := f.matrix g (b.w.bit k)
    Mᵀ = M ∧ Optics.finite M := by
  have ht := b.geodesic.zero.ge.trans (b.w.start k)
  obtain ⟨hre,_,him⟩ := f.parts g ht
  rw [p.sample ht] at hre him
  obtain ⟨hz,hp⟩ := (b.record.bit k).2
  have h := p.tide f ht
  have he : 1 < (f.index g (b.w.bit k)).re := hp.trans_eq hre.symm
  have hq := h.simple ⟨him.mpr hz,.inr he⟩
  have hk : early (f.matrix g (b.w.bit k)) = false :=
    decide_eq_false (not_lt_of_ge (zero_le_one.trans he.le))
  rw [hk] at hq
  exact ⟨h.sym,hq⟩

theorem principal (f : Axes b) (k : ℕ) :
    let M := f.matrix g (b.w.bit k)
    ∃ u v w, Optics.Star M u v w ∧
      (∃! a, PrincipalRest M u v w a) ∧
      ∀ a, PrincipalRest M u v w a → (Optics.result M).G = a.G^2 := by
  obtain ⟨hm,u,v,w,hs⟩ := p.simple f k
  exact ⟨u,v,w,hs,Principal.principal hm hs⟩

theorem negative_principal (f : Axes b) (i : ℕ) (hi : b.w.initial ≤ i) :
    let M := f.matrix g (b.w.hit i)
    ∃ u v w, Optics.Star M u v w true ∧
      (∃! a, PrincipalRest M u v w a) ∧
      ∀ a, PrincipalRest M u v w a → (Optics.result M true).G = a.G^2 := by
  have ht := b.geodesic.zero.ge.trans (b.w.begin i)
  obtain ⟨hre,_,him⟩ := f.parts g ht
  rw [p.sample ht] at hre him
  obtain ⟨hz,hp⟩ := (b.record.hit i hi).2
  have he : (f.index g (b.w.hit i)).re < 0 := hre.trans_lt hp
  have hq := (p.tide f ht).principal ⟨him.mpr hz,.inl he⟩
  have hk : early (f.matrix g (b.w.hit i)) = true := decide_eq_true he
  rwa [hk] at hq

end Actual

end
end Tidal.Letter
