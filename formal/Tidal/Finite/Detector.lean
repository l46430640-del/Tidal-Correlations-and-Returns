import Tidal.Finite.Prefix
import Tidal.Boost.Regular

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse BianchiIX
open scoped Classical

/-! A finite record is read directly from the tidal matrix of a
four-dimensional free fall in the perturbed metric. -/

open Selection

def measurement (g : Weaver.Metric) (T θ : ℝ → ℝ) (v : ℝ → Particle.Velocity) (t : ℝ) :=
  Vacuum.reading g (Weaver.radius (T t,θ t)) (v t)

def Observed (g : Weaver.Metric) (A B x : ℝ) (N : ℕ) (y : ℝ) (w : Particle.Velocity) :=
  ∃ (E L : ℝ) (T θ τ : ℝ → ℝ) (v : ℝ → Particle.Velocity) (m : ℕ → ℝ),
    T 0 = A ∧ θ 0 = y ∧ v 0 = w ∧ τ 0 = 0 ∧ E < L ∧ T L = B ∧
    StrictMonoOn T (Icc 0 L) ∧ StrictMonoOn τ (Icc 0 L) ∧
    (∀ X Y : ℝ, ∃ ξ η : ℝ → ℝ, ξ 0 = X ∧ η 0 = Y ∧
      ∀ t ∈ Icc 0 L, Vacuum.FallAt g T ξ η θ τ v t) ∧
    (∀ t ∈ Icc 0 E, Matrix.trace ((measurement g T θ v t)^2) ≠ 0) ∧
    Prefix x N E (fun t => special (measurement g T θ v t)) m

variable {a b : Train} {x C σ c l ε δ d y : ℝ} {j : ℕ → ℕ} {N : ℕ} {u : Flux.Base}

theorem evaluate (h : Setup δ d C σ u) (e : Timing.Chain b x j C)
    (ha : Launch a (datum u (l+ε))) (q : Tube b a (margin d) (j N))
    (z : Vacuum.World u c l (margin d) ε) (hy : y ∈ second d)
    {w : Particle.Velocity} (hw : w.unit) : Observed z.g (u 0) (levelAt b (j N)) x N y w := by
  obtain ⟨L,⟨he,hl⟩,hL⟩ := q.reach
  obtain ⟨θ,v,hg,hy',hw'⟩ :
      ∃ θ v, Particle.Geodesic a.o θ v ∧ θ 0 = y ∧ v 0 = w :=
    ⟨_,_,Particle.all_directions ha.start c y w hw⟩
  have hy₀ : θ 0 ∈ second d := hy'.symm ▸ hy
  have p : Piece a θ (margin d) (j N) :=
    ⟨ha.zero,fun i hi => ⟨(q.tests i hi).1,fun t ht =>
      (shelter h ha q.speed hg hy₀ (active ht) ((before_cap hi ht).trans (he.trans hl).le)).1⟩⟩
  have adj (t : ℝ) (ht : t ∈ Icc 0 L) : Vacuum.Local z.g a.o c t (θ t) :=
    local_right h ha q.speed hg hy₀ z (ha.start.le.trans ht.1) (ht.2.trans_lt hl)
  have read (t : ℝ) (ht : t ∈ Icc 0 (crest a (j N))) :
      measurement z.g a.o.T θ v t = Boost.rest (body a θ t) (lapse a.o t (θ t)) (v t) := by
    have h₀ := ha.start.le.trans ht.1
    rw [measurement,show Weaver.radius (a.o.T t,θ t) = Vacuum.site a.o t (θ t) by
      simp [Weaver.radius,Vacuum.site,a.o.area_eq h₀]]
    exact (adj t (Icc_subset_Icc_right he.le ht)).reading_eq z.regular h₀ (hg.unit _ ht.1)
  obtain ⟨m,hm⟩ := reproduce e q p
    (F := fun t => special (measurement z.g a.o.T θ v t)) (by
      intro t ht
      have h₀ := ha.start.le.trans ht.1
      rw [read _ ht]
      exact Boost.index (hg.unit _ ht.1) (pose_valid h₀ _) (lapse_pos h₀ _))
  refine ⟨_,L,a.o.T,θ,Particle.proper a.o θ v,v,m,?_,hy',hw',?_,he,hL,
    a.o.T_strict.mono (fun _ ht => ha.start.le.trans ht.1),
    hg.strict.mono Icc_subset_Ici_self,?_,?_,hm⟩
  · rw [← ha.start,Domain.launch_T ha]
  · simp [Particle.proper,primitive]
  · intro X Y
    obtain ⟨ξ,η,hξ,hη,hf⟩ := Vacuum.lift z.regular hg c X Y
    exact ⟨ξ,η,hξ,hη,fun t ht => hf t ht.1 ((adj t ht).point (ha.start.le.trans ht.1))⟩
  intro t ht
  obtain ⟨i,hi,hj⟩ := locate (show t ∈ Icc (a.z 0) (crest a (j N)) from by rwa [ha.zero])
  obtain ⟨_,_,hc⟩ := (p.test _ hi).inspect hj
  rw [read _ ht]
  exact (Boost.regular (hg.unit _ ht.1) (pose_valid (active hj) _) (lapse_pos (active hj) _)).mpr hc.1

end
end Tidal.Finite
