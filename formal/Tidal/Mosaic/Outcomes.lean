import Tidal.Mosaic.Flight
import Tidal.Island.Fall

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Horizon Landing Regularity
variable {l h q ε δ : ℝ} {K J : Set ℝ}
variable {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {S : Set Launch} {D : ℝ}
open Pilot Island
variable {m : Charge} {p : Plane} {n : ℤ} {α : Plane → Plane} {L : Set Plane} {M : ℝ}
  {β : ℝ → Plane}

def Tail (g G : World) (a : ℝ → ℝ) :=
  ∀ᶠ t in atTop, (g.record t).Germ (G.record t) (a t)

def Normal (g G : World) (x : ℝ) : Option (Set ℝ) → Prop
  | none => Tail g G (fun _ => x)
  | some J => Terminal G x ∧ parameter G x ∈ J

def Passenger (g G : World) (a : ℝ → ℝ) : Option (Set ℝ) → Prop
  | none => Tail g G a
  | some J => ∃ q ∈ J, Fall G a q

omit [Fintype ι] in
theorem unshift (hg : Solution P g) (hG : Solution P G)
    (hx : (g.record A).Germ (G.record A) (x+n • P)) :
    (g.record A).Germ (G.record A) x := by
  have hl {g : World} (h : Solution P g) : (g.record A).move (n • P) = g.record A := by
    simpa using (Piece.loop (h.loop A)).zsmul n 0
  simpa only [hl hg,hl hG] using Piece.Germ.move hx

namespace Batch
variable (H : Batch o κ c θ P s r δ R a b Z g G w T U)
include H

theorem normal (hx : x ∈ U i) : Normal g G x (Z i) := by
  cases hi : Z i with
  | none =>
    rw [(H.retained hi).2.2] at hx
    exact (eventually_ge_atTop (clock o κ s)).mono fun _ ht => H.radial_tail hi hx ht
  | some J => exact refuge H.joined.result (H.shelter (H.changed hi) hx)

theorem passenger (hm : 0 < m.twist)
    (hf : ∀ t ≥ clock o κ s, Flight (metric G m) β t)
    (hb : β (clock o κ s) = α p)
    (hx : α p 0+n • P ∈ Icc (a i+2*r) (b i-2*r)) (hc : p ∈ Pilot.cell P 0) (hp : p ∈ L)
    (he : p ∉ H.misses hm α L) :
    Passenger g G (fun t => β t 0) (Z i) := by
  have eq (u) (hu : clock o κ s ≤ u) :
      track H.joined.result H.joined.room.period hm (clock o κ s) (α p) u = β u := by
    rw [← hb]
    exact Flies.unique (B := u) (fun t ht => hf _ ht.1)
      H.joined.result H.joined.room.period hm (right_mem_Icc.mpr hu)
  cases hi : Z i with
  | none =>
    change Tail _ _ _
    filter_upwards [eventually_ge_atTop (clock o κ s)] with t ht
    have hh := H.keeps hi hm (p := α p) (n := n)
      ⟨by linarith only [hx.1,H.joined.room.margin],by linarith only [hx.2,H.joined.room.margin]⟩ ht
    rw [eq _ ht] at hh
    exact unshift H.joined.base H.joined.result hh
  | some J =>
    have hl := H.changed hi
    have ht := time_mono H.time hl.later.le κ
    have hh := H.lands_at hi hm hx hc hp he
    rw [eq _ ht] at hh
    exact falling H.joined.result hm (fun _ hu => hf _ (ht.trans hu)) (H.shelter hl hh)

theorem endings (hi : Z i = some J) : Arcs (U i) ∧ Kasner G (U i) := by
  obtain ⟨ha,hc,_⟩ := (H.changed hi).closed
  refine ⟨ha,Ends.kasner ?_ hc⟩
  intro x hx
  have hh := H.normal hx
  rw [hi] at hh
  exact hh.1

end Batch

end
end Tidal.Mosaic
