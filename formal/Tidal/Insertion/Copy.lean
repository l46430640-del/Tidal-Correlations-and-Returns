import Tidal.Insertion.Place
import Tidal.Prescription.Design
import Tidal.Mosaic.Outcomes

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
variable {C a b D H δ : ℝ} {R : ℝ → ℝ} {V : World}
open Mosaic
variable {ι : Type} [Fintype ι] {l h : ι → ℝ} {i : ι} {Y : ι → World}
  {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {J : Set ℝ}
  {α β : ℝ}
structure Copy (P : ℝ) (G : World) (o : Turn.Orbit) (κ c L r δ : ℝ)
    (R : ℝ → ℝ) (l h : ι → ℝ) (Z : ι → Option (Set ℝ)) (W V : World)
    (Y : ι → World) (T : ι → ℝ) (U : ι → Set ℝ) : Prop where
  batch : Batch o κ c 0 L o.a r δ R l h Z W V Y T U
  room : Room P r l h
  solution : Solution P G
  inner : ∀ i x, x ∈ band l h r i → full V (clock o κ o.a,x) = full G (clock o κ o.a,x)

theorem Chosen.many (q : Chosen P E d r ε k g o κ c L F D W R)
    (hg : Homogeneous.Branch P g) (hd : 0 < d) (he : 0 < ε)
    (hw : Room P r l h) (hs : ∀ i, band l h r i ⊆ Ioo d (P-d))
    (hz : ∀ i, Prescription.Available (Z i)) (hδ : 0 < δ) (hk : 1 ≤ k) :
    ∃ G V Y T U, Copy P (act (-F) G) o κ c L r δ R l h Z W V Y T U ∧
      Installed P E d g (act F V) G ∧ Close k E (ε+ε) (full G) (full g) := by
  have ha (i : ι) : admissible κ 0 (l i) (h i) (Z i) := fun J hj =>
    ⟨fun x hx => q.angle _ (hw.fit i ⟨by linarith [hw.margin,hx.1],
      by linarith [hw.margin,hx.2]⟩),hz i J hj⟩
  obtain ⟨V,Y,T,U,H,hc⟩ := batch q.survey q.radial le_rfl q.budget
    (by rw [q.start]; exact q.small) (change_period hw q.long) ha hδ
    (show 0 < ε/(1+exp (-F)) by positivity) hk
  have hj := H.joined
  rw [q.start] at hj hc
  obtain ⟨G,hG,hh⟩ := q.paste hw.period hg hd he hj.result
    (fun _ hx hy => same_outside hj hs q.long hx hy) hc
  exact ⟨G,V,Y,T,U,⟨H,hw,law hG.toSolution _,fun i x hx => by
    rw [q.start]; exact unscale (hG.inner x (hs i hx))⟩,hG,hh⟩

end
end Tidal.Insertion
