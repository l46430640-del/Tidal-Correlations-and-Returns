import Tidal.Insertion.Accuracy
import Tidal.Insertion.Period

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
open Collar (Piece)
open Regularity
variable {V : World} {S : Set ℝ}

open scoped Classical in
def overlay (S : Set ℝ) (u v : Piece) : Piece where
  p := fun j x => (if x ∈ S then v else u).p j x
  d := fun x => (if x ∈ S then v else u).d x
  q := fun x => (if x ∈ S then v else u).q x

theorem middle (ho : IsOpen S) (hx : x ∈ S) (u v : Piece) :
    (overlay S u v).Germ v x :=
  (ho.eventually_mem hx).mono fun y hy =>
    ⟨fun _ => by simp [overlay,hy],by simp [overlay,hy],by simp [overlay,hy]⟩

theorem side {r : Piece} (h : ∀ y ∈ S, u.Germ r y) (hv : v.Germ r x) :
    (overlay S u v).Germ u x := by
  filter_upwards [hv] with y hy
  by_cases hh : y ∈ S
  · exact (show (overlay S u v).Same v y from
      ⟨fun _ => by simp [overlay,hh],by simp [overlay,hh],by simp [overlay,hh]⟩).trans
        (hy.trans (h y hh).self_of_nhds.symm)
  exact ⟨fun _ => by simp [overlay,hh],by simp [overlay,hh],by simp [overlay,hh]⟩

structure Installed (P E d : ℝ) (g V G : World) : Prop extends Solution P G where
  inner : ∀ x ∈ Ioo d (P-d), full V (E,x) = full G (E,x)
  outer : ∀ x ∈ Ico 0 P, x ∉ Ioo (d/8) (P-d/8) → (G.record E).Germ (g.record E) x

theorem place (hp : 0 < P) (h : Branch P g) (hd : 0 < d)
    (hw : Solution L W) (hv : Solution L V)
    (he : ∀ x ∈ Ioo d (P-d), (patch g E P d w).Germ (W.record E) x)
    (hu : ∀ x ∈ Icc 0 P, x ∉ Ioo d (P-d) → (V.record E).Germ (W.record E) x)
    (ha : Accurate k ε E P (patch g E P d w) g)
    (hr : 0 ≤ r) (hc : Close k E r (full V) (full W)) :
    ∃ G, Installed P E d g V G ∧ Close k E (r+ε) (full G) (full g) := by
  let u := patch g E P d w
  let b := overlay (Ioo d (P-d)) u (V.record E)
  have outside (x : ℝ) (hx : x ∈ Icc 0 P) (hy : x ∉ Ioo (d/8) (P-d/8)) :
      b.Germ (g.record E) x :=
    (side he (hu x hx (fun z => hy ⟨by linarith [z.1],by linarith [z.2]⟩))).trans (rim h hd hy w E)
  have hb (x) (hx : x ∈ Ioo 0 P) : b.Valid x := by
    by_cases hy : x ∈ Ioo d (P-d)
    · exact (middle isOpen_Ioo hy u _).valid (hv.valid E x)
    exact (side he (hu x (Ioo_subset_Icc_self hx) hy)).valid (valid h hd w E x)
  obtain ⟨G,hG,hs⟩ := develop hp h hb
    (outside 0 (left_mem_Icc.mpr hp.le) (fun z => by linarith [z.1]))
    (outside P (right_mem_Icc.mpr hp.le) (fun z => by linarith [z.2]))
  refine ⟨G,⟨hG,fun x hx => ?_,fun x hx hy =>
    (hs x hx).trans (outside x (Ico_subset_Icc_self hx) hy)⟩,
    plus hp h.toSolution hG hw hv ha hr hc (fun x hx => ?_)⟩
  · have hx' : x ∈ Ico 0 P := ⟨by linarith [hx.1],by linarith [hx.2]⟩
    exact agree hv hG ((hs x hx').trans (middle isOpen_Ioo hx ..)).symm
  by_cases hy : x ∈ Ioo d (P-d)
  · exact Or.inr ⟨(hs x hx).trans (middle isOpen_Ioo hy ..),(he x hy).symm⟩
  exact Or.inl ((hs x hx).trans (side he (hu x (Ico_subset_Icc_self hx) hy)))

end
end Tidal.Insertion
