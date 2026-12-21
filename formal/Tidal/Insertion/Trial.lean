import Tidal.Insertion.Flight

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
/-- Reference for a retained oscillatory interval. The normalized radial
solution may have a larger period. The physical coordinates run from
0 to P and no point of the open interval is a pole. -/
structure Source (P : ℝ) (X : World) : Prop where
  radial : ∃ o κ c θ L F C W, Generic.Survey o C ∧ Radial o κ c θ L W ∧ P < L ∧
    (∀ x ∈ Ioo 0 P, sin (θ+exp κ*x) ≠ 0) ∧ X = act F W

theorem Chosen.source (q : Chosen P E d r ε k g o κ c L F D W R) :
    Source P (act F W) :=
  ⟨⟨o,κ,c,0,L,F,D,W,q.survey,q.radial,q.long,q.angle,rfl⟩⟩

structure Trial (X : World) (hg : Solution P g) (hG : Solution P G) (hp : 0 < P) (hΞ : 0 < Ξ)
    (A B ε : ℝ) (k : ℕ) (f : ℝ → ℝ) (K : Set ℝ) : Prop where
  source : Source P X
  arcs : Arcs K
  inside : K ⊆ Ico 0 P
  physics : Kasner G K
  accuracy : Close k A ε (full G) (full g)
  normals : volume {x ∈ Ico 0 P | ¬Successful X G K x (f x) ε} ≤ ENNReal.ofReal ε
  flights : ∀ μ, ‖μ‖ ≤ B → volume (escape X hg hG hp hΞ A B ε f μ) ≤ ENNReal.ofReal ε

theorem trial (hg : Homogeneous.Branch P g) (hp : 0 < P) (hΞ : 0 < Ξ)
    (hf : Profile f) (hB : P ≤ B) (hε : 0 < ε) (k : ℕ) (A : ℝ) :
    ∃ X G K, ∃ hG : Solution P G, Trial X hg.toSolution hG hp hΞ A B ε k f K := by
  obtain ⟨α,β,hh⟩ := hg.roots
  obtain ⟨d,hd,N,r,K,l,h,Z,hs,he,he'⟩ := design hp hf hε hB
  obtain ⟨E,hA,hE,choose⟩ := later hg hp hd hs.margin β A
  obtain ⟨u,hu,prep⟩ := prepare hg.toSolution hp hΞ (isCompact_closedBall (0:Launch) B)
    hε (lt_min hs.margin one_pos) k A E
  obtain ⟨o,κ,c,L,F,C,W,R,q⟩ := choose (k+1) _ (half_pos hu)
  obtain ⟨M,hl,hm⟩ := uniform hΞ o κ c F B
  obtain ⟨b,hb⟩ := ceiling g Ξ A E B
  obtain ⟨s,hs₀,h₁,h₂⟩ := fee (C := 2*Impulse.box M (B+b+1)) hε
    (by unfold Impulse.box; positivity)
  obtain ⟨δ,hδ,hδ'⟩ := allowance hs₀ N
  obtain ⟨G,V,Y,T,U,H,hG,ha⟩ := q.many hg hd (half_pos hu) hs.room hs.usable hs.targets hδ
    (by omega)
  rw [add_halves] at ha
  obtain ⟨ha',hv⟩ := prep hG.toSolution ha
  obtain ⟨h₃,h₄,h₅⟩ := H.arcs
  refine ⟨act F W,G,region U Z,hG.toSolution,q.source,h₃,h₄,h₅,ha',
    H.normals hs (hδ'.trans h₁) he hε,fun μ hμ => ?_⟩
  exact flight_budget H hs hg hh hG.toSolution hp hΞ hB hμ hε
    (by rw [q.start]; exact hA) (by rw [q.start]; exact hE)
    (by rw [q.start]; exact hv) (b := b) (by rw [q.start]; exact hb μ hμ)
    hl (hm μ hμ) he' ((mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hδ')
      (by positivity)).trans h₂)

end
end Tidal.Insertion
