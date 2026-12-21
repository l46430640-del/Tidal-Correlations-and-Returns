import Tidal.Insertion.Sequence

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Insertion
noncomputable section
open scoped NNReal

open Real Quadrature Reduced
open scoped ContDiff ENat
variable {g G W : World} {P L t A B E c x y z r d ε F κ θ : ℝ} {o : Turn.Orbit}
  {k j : ℕ} {p : Weaver.Point} {m : Pilot.Charge} {u v : Collar.Piece}
open Homogeneous
variable {w : Turn.State} {ν : ℝ}
open Landing Horizon Regularity
variable {C a b D δ : ℝ} {R : ℝ → ℝ} {V : World}
open Mosaic
variable {N : ℕ} {l h : Fin N → ℝ} {i : Fin N} {Y : Fin N → World}
  {Z : Fin N → Option (Set ℝ)} {U : Fin N → Set ℝ} {T : Fin N → ℝ} {J : Set ℝ}
  {α β : ℝ}
open Pilot Island
open scoped ENNReal
variable {p₀ : Plane} {γ : ℝ → Plane} {n : ℤ} {M : ℝ} {u₀ : ℝ → ℝ}
open Prescription
variable {Φ : Plane → ℝ → Plane} {f : ℝ → ℝ} {K S : Set ℝ} {q : ℝ} {μ : Plane}
  {Ξ : ℝ} {hp : 0 < P} {hΞ : 0 < Ξ}

def large (P d : ℝ) := Icc (2*d) (P-2*d)
def quiet (d : ℝ) := Icc (d/32) (d/16)

def From (E : ℝ) (W G : World) (U : Set ℝ) :=
  ∀ t ≥ E, ∀ x ∈ U, (W.record t).Germ (G.record t) x

theorem inner (q : Chosen P E d r ε k g o κ c L F D W R)
    (hi : Installed P E d g (act F W) G) (hr : r < d) :
    From E (act F W) G (large P d) := by
  intro t ht x hx
  refine shield q.budget (law q.radial.toSolution F) hi.toSolution (fun s hs y =>
    (q.radial.speed_eq (q.start.trans_le hs.1) y).le) (fun y hy => ?_) ht
  obtain ⟨hl,hu⟩ := abs_le.mp (hy.trans q.small)
  exact hi.inner y ⟨by linarith only [hx.1,hl,hr],by linarith only [hx.2,hu,hr]⟩

theorem outer (hg : Homogeneous.Branch P g) (hh : Roots g α β)
    (hi : Installed P E d g V G) (hd : 0 < d) (hp : 4*d < P)
    (hr : β⁻¹*exp (-E) ≤ d/64) : From E g G (quiet d) := by
  intro t ht x hx
  refine shield (Horizon.exponential (inv_pos.mpr hh.positive)) hg.toSolution hi.toSolution
    (fun s _ y => hg.light hh s y) (fun y hy => ?_) ht
  obtain ⟨hl,hu⟩ := abs_le.mp (hy.trans hr)
  exact agree hg.toSolution hi.toSolution
    (hi.outer y ⟨by linarith [hx.1],by linarith [hx.2]⟩
      (fun h => by linarith [hx.2,h.1])).symm

structure Split (P A d : ℝ) (g X G : World) : Prop where
  margin : 0 < d
  wide : 4*d < P
  reference : Source P X
  solution : Solution P G
  protects : ∃ E ≥ A, From E X G (large P d) ∧ From E g G (quiet d)

theorem split (hg : Homogeneous.Branch P g) (hd : 0 < d) (hp : 4*d < P)
    (hε : 0 < ε) (A : ℝ) (k : ℕ) :
    ∃ X G, Split P A d g X G ∧ Close k A ε (full G) (full g) := by
  have hp' : 0 < P := by linarith
  obtain ⟨α,β,hh⟩ := hg.roots
  obtain ⟨E,hE,hE',hh'⟩ := later hg hp' hd (show 0 < d/64 by positivity) β A
  obtain ⟨u,hu,hc⟩ := tolerance hp' (sol hg.toSolution) k E |A-E| hε
  obtain ⟨o,κ,c,L,F,C,W,R,q⟩ := hh' k _ (half_pos hu)
  obtain ⟨G,hi,h₀⟩ := q.single hp' hg hd (half_pos hu)
  rw [add_halves] at h₀
  exact ⟨act F W,G,⟨hd,hp,q.source,hi.toSolution,E,hE,inner q hi (by linarith),
    outer hg hh hi hd hp hE'⟩,hc _ (sol hi.toSolution) h₀ A le_rfl⟩

end
end Tidal.Insertion
