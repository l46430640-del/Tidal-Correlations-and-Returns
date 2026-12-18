import Tidal.Liouville.Tail

open Set Filter Topology Real
namespace Tidal.Liouville
noncomputable section
open Turn Particle Particle.Sky MeasureTheory
open scoped Classical ENNReal

open Tidal.Data
variable {o : Orbit} {C s t : ℝ} {a : Mark} {p : ℝ → Plane}

def drift (o : Orbit) (a : Mark) (s : ℝ) := M a*(budget o s+2*o.n s)

theorem drift_zero (h : Tail o C) (a : Mark) : Tendsto (drift o a) atTop (𝓝 0) := by
  have he := ((vanishes_budget o).add ((vanishes_n h).const_mul 2)).const_mul (M a)
  rw [mul_zero,add_zero,mul_zero] at he
  exact he

theorem momentum_drift (h : Tail o C) (hp : Flight o a p) (hs : 0 ≤ s) (ht : s ≤ t) :
    |p s 1-p t 1| ≤ drift o a s-drift o a t := by
  apply variation (f := fun u => p u 1) ht
  intro u hu
  have hx := hp.zero.le.trans (hs.trans hu.1)
  refine ⟨_,_,hp.momentum (hs.trans hu.1),
    ((dbudget hx).add (((o.flow _ hx).hn).const_mul 2)).const_mul (M a),?_⟩
  have hr := o.rpos hx
  have ht := o.φpos hx
  have hf := (force_le a (p u 0) (p u 1) (back_good hx)).trans (bounds h hx a).1
  have hl := (L_le a (back o u) (p u 0)).trans (bounds h hx a).2
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hr,abs_mul,abs_of_pos ht]
  linarith only [mul_le_mul_of_nonneg_left hf hr.le,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_right (h.speed hx) (M_pos a).le]

structure Arrives (o : Orbit) (a : Mark) (p : ℝ → Plane) (q : Plane) : Prop where
  tends : Tendsto p atTop (𝓝 q)
  angle : ∀ t ≥ 0, |p t 0-q 0| ≤ budget o t
  rho : ∀ t ≥ 0, |p t 1-q 1| ≤ drift o a t

theorem arrives (h : Tail o C) (hp : Flight o a p) : ∃ q, Arrives o a p q := by
  obtain ⟨x,hx,h1⟩ := convergence (f := fun t => p t 0) (vanishes_budget o)
    fun _ hs _ ht => by rw [abs_sub_comm]; exact hp.causal h (hp.zero.le.trans hs) ht
  obtain ⟨y,hy,h2⟩ := convergence (f := fun t => p t 1) (drift_zero h a)
    fun _ hs _ ht => momentum_drift h hp hs ht
  refine ⟨![x,y],tendsto_pi_nhds.mpr ?_,h1,h2⟩
  intro i
  fin_cases i
  · exact hx
  exact hy

def endpoint (o : Orbit) (a : Mark) (v : Plane) : Plane := limUnder atTop (path o a v)

theorem arrival (h : Tail o C) (h0 : o.a = 0) (a : Mark) (v : Plane) :
    Arrives o a (path o a v) (endpoint o a v) := by
  obtain ⟨q,hq⟩ := arrives h (flies h0 a v)
  rwa [endpoint,hq.tends.limUnder_eq]

theorem dominated (h : Tail o C) (h0 : o.a = 0) (a : Mark) (S : Set Plane) :
    volume (endpoint o a ⁻¹' S) ≤ volume S :=
  limit_le a (State.chart o 0) (fun v => (arrival h h0 a v).tends) S

theorem generic (h : Tail o C) (h0 : o.a = 0) (a : Mark) :
    ∀ᵐ v ∂volume, endpoint o a v 1 ≠ 0 ∧ sin (endpoint o a v 0) ≠ 0 := by
  have hz : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  have hs : ∀ᵐ y : ℝ ∂volume, sin y ≠ 0 := by
    rw [ae_iff]
    apply measure_mono_null _ ((countable_range (fun n : ℤ => n*π)).measure_zero volume)
    intro y hy
    exact sin_eq_zero_iff.mp (not_not.mp hy)
  have hf : ∀ v, Tendsto (fun t => sheet a (State.chart o 0) t v) atTop (𝓝 (endpoint o a v)) :=
    fun v => (arrival h h0 a v).tends
  exact (limit_ae a _ hf 1 hz).and (limit_ae a _ hf 0 hs)

end
end Tidal.Liouville
