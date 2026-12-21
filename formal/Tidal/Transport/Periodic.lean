import Tidal.Transport.Volume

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

variable {B D L M : ℝ} {U : Set Space} {f : ℝ → ℝ}

open Pilot (jump Deck)
variable {k : ℤ}

theorem initial_deck (s : Model) (μ : Plane) : Deck s.P (Prescription.launch s.b μ) := by
  apply Pilot.translate_deck
  intro x
  simp only [Marked.pairing,s.initial.loop 0 x,s.initial.loop 1 x]

theorem motion (hT : s.A ≤ T) (μ : Plane) : Deck s.P (fun q => FreeFall.phase s μ q T) :=
  ((Pilot.model s.solution s.period
    (show 0 < (Reduced.charge s.K μ).twist from s.positive)).deck hT).comp (initial_deck s μ)

theorem track_add (hT : s.A ≤ T) (μ q : Plane) (k : ℤ) :
    track s μ (q+jump s.P k) T = track s μ q T+k • s.P := congrFun (motion hT μ q k) 0

theorem tangent_add (hT : s.A ≤ T) (μ q : Plane) (k : ℤ) :
    tangentAt s μ (q+jump s.P k) T = tangentAt s μ q T := by
  have he : FreeFall.phase s μ (q+jump s.P k) T = FreeFall.phase s μ q T+jump s.P k :=
    motion hT μ q k
  have hv := FreeFall.valid s μ
  have hh {f : Scalar} (hf : Smooth s.P f) (x : ℝ) : f (T,x+k • s.P) = f (T,x) :=
    (hf.loop T).zsmul k x
  simp only [tangentAt,FreeFall.velocity,FreeFall.site,he,FreeFall.shell,Pilot.Form.ham,
    Pilot.Form.square,Pi.add_apply,Pilot.jump_zero,Pilot.jump_one,add_zero,
    hh hv.l,hh hv.m,hh hv.k,hh hv.speed]

theorem periodic (s : Model) (T x : ℝ) (k : ℤ) :
    s.N (T,x+k • s.P) = s.N (T,x) ∧ s.G (T,x+k • s.P) = s.G (T,x) ∧
    s.H (T,x+k • s.P) = s.H (T,x) ∧
    ∀ v, FreeFall.direction s (T,x+k • s.P) v = FreeFall.direction s (T,x) v := by
  have hf : Marked.fields s.A s.K s.b s.g (T,x+k • s.P) =
      Marked.fields s.A s.K s.b s.g (T,x) :=
    (show Function.Periodic (fun y => Marked.fields s.A s.K s.b s.g (T,y)) s.P from
      (Marked.evolves s.solution s.initial s.A s.K).period T).zsmul k x
  have hv : s.g.v (T,x+k • s.P) = s.g.v (T,x) :=
    (show Function.Periodic (fun y => s.g.v (T,y)) s.P from s.solution.driven.period T).zsmul k x
  have he : s.g.f (T,x+k • s.P) = s.g.f (T,x) := (s.solution.first.loop T).zsmul k x
  have hq : s.g.q (T,x+k • s.P) = s.g.q (T,x) := (s.solution.second.loop T).zsmul k x
  simp only [FreeFall.direction,Model.N,Model.R,Model.D,Model.V,Model.U,World.twist,Model.G,
    Model.H,Marked.gauge,AreaWave.a,AreaWave.l,AreaWave.b,hv,he,hq,hf]
  exact ⟨trivial,trivial,trivial,fun _ => trivial⟩

theorem evolve_deck (hT : s.A ≤ T) (μ : Plane) : Deck s.P (evolve s μ T) := by
  intro q k
  obtain ⟨_,hg,hh,_⟩ := periodic s T (track s μ q T) k
  have he : FreeFall.phase s μ (q+jump s.P k) T = FreeFall.phase s μ q T+jump s.P k :=
    motion hT μ q k
  ext i
  fin_cases i
  · exact track_add hT ..
  change momentum s μ (q+jump s.P k) T = momentum s μ q T+0
  simp only [momentum,kinetic,he,track_add hT,current,hg,hh,Pi.add_apply,Pilot.jump_one,add_zero]

theorem primitive_eq {f g : ℝ → ℝ} (he : ∀ T ≥ s.A, f T = g T) :
    primitive s.A f = primitive s.A g := by
  unfold primitive
  exact funext fun t => congrArg (fun a : ℝ → ℝ => ∫ u in s.A..t, a u)
    (show (fun u => f (max s.A u)) = fun u => g (max s.A u) from funext fun _ => he _ (le_max_left ..))

theorem orbit_add (s : Model) (μ q : Plane) (k : ℤ) (i : Fin 2) :
    orbit s μ (q+jump s.P k) i = orbit s μ q i := by
  apply primitive_eq
  intro T ht
  simp only [component,vector,FreeFall.tangent,tangent_add ht,track_add ht,(periodic ..).2.2.2]

theorem elapsed_add (s : Model) (μ q : Plane) (k : ℤ) :
    elapsed s μ (q+jump s.P k) = elapsed s μ q := by
  apply primitive_eq
  intro T ht
  rw [FreeFall.rate,FreeFall.rate,tangent_add ht,track_add ht,(periodic ..).1]

end
end Tidal.Transport
