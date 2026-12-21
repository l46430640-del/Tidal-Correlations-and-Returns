import Tidal.LongCurve.First
import Tidal.Insertion.Result

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}
open Homogeneous Quadrature Insertion Reduced Landing
open scoped ContDiff ENat
variable {P A E F d θ κ ν x₀ α β : ℝ} {g G W : World} {Y : ℝ → World}

structure Family (P E d : ℝ) (m : ℕ) (g : World) (v : Datum) (Y : ℝ → World) : Prop where
  zero : Y 0 = g
  solutions : ∀ ε, Solution P (Y ε)
  trace : ∀ ε, ∀ x ∈ Ico 0 P,
    ((Y ε).record E).Germ (patch g E P d (input m g E v ε)) x

theorem family (hg : Branch P g) (hp : 0 < P) (hd : 0 < d) (hm : 2 ≤ m) (E : ℝ) (v : Datum) :
    ∃ Y, Family P E d m g v Y := by
  classical
  have h (ε : ℝ) : ∃ G, Solution P G ∧ ∀ x ∈ Ico 0 P,
      (G.record E).Germ (patch g E P d (input m g E v ε)) x :=
    develop hp hg (fun x _ => Insertion.valid hg hd _ E x)
      (rim hg hd (fun h => by linarith [h.1]) _ E) (rim hg hd (fun h => by linarith [h.2]) _ E)
  choose Y hs ht using h
  refine ⟨fun ε => if ε = 0 then g else Y ε,by simp,fun ε => ?_,fun ε x hx => ?_⟩
  · split
    · exact hg.toSolution
    exact hs ε
  split
  · subst ε
    rw [at_zero hm,unchanged hg]
    exact Collar.Piece.germ ..
  exact ht ε x hx

namespace Family
variable (q : Family P E d m g v Y)
include q

theorem across (hg : Branch P g) (hd : 0 < d) (hp : 4*d < P)
    (ε : ℝ) (hx : x₀ ∈ Ioo (-(d/8)) P) :
    full (Y ε) (E,x₀) = Reduced.slice E (patch g E P d (input m g E v ε)) x₀ := by
  have hf := q.solutions ε
  rcases le_or_gt 0 x₀ with h₀|h₀
  · exact (through (hf.through E) x₀).trans (germ (q.trace ε _ ⟨h₀,hx.2⟩) E)
  have hr := rim hg hd (show x₀+P ∉ Ioo (d/8) (P-d/8) from fun h =>
    by linarith [h.2,hx.1]) (input m g E v ε) E
  have he := (q.trace ε (x₀+P) ⟨by linarith [hx.1],by linarith⟩).trans hr
  have hu := rim hg hd (show x₀ ∉ Ioo (d/8) (P-d/8) from fun h =>
    by linarith [h.1]) (input m g E v ε) E
  exact ((periodic hf E x₀).symm.trans (agree hf hg.toSolution he)).trans
    (((periodic hg.toSolution E x₀).trans (through (hg.toSolution.through E) _)).trans (germ hu E).symm)

theorem regular (hg : Branch P g) (hd : 0 < d) (hp : 4*d < P) (x : ℝ) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => full (Y z.1) (E,z.2)) (0,x) := by
  obtain ⟨n,hn⟩ := Voyage.represent (show 0 < P by linarith) x
  have he : x+n • P ∈ Ioo (-(d/8)) P := ⟨by linarith [hn.1],hn.2⟩
  let f := fun z : ℝ × ℝ => (z.1,z.2+n • P)
  have ht : ContDiffAt ℝ ∞ f (0,x) := by unfold f; fun_prop
  have hs := (at_slice m g E P d v (x+n • P)).comp (f := f) (0,x) ht
  apply hs.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.continuousAt.comp ht.continuousAt).eventually
    (isOpen_Ioo.eventually_mem he)] with z hz
  exact (((periodic (q.solutions z.1) E).zsmul n z.2).symm).trans (q.across hg hd hp z.1 hz)

end Family

end
end Tidal.LongCurve
