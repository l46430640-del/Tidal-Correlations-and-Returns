import Tidal.Mosaic.Room

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}

def field (g : World) (w : ι → World) (B : ℝ) :=
  assemble (g.record B) (fun i => (w i).record B)

structure Assembly (P B r : ℝ) (a b : ι → ℝ) (g : World) (w : ι → World)
    (G : World) : Prop where
  room : Room P r a b
  base : Solution P g
  pieces : ∀ i, Solution P (w i)
  support : Supports P r a b (g.record B) (fun i => (w i).record B)
  result : Solution P G
  record : G.record B = field g w B

theorem exists_solution (h : Room P r a b) (hg : Solution P g) (hw : ∀ i, Solution P (w i))
    (hf : Supports P r a b (g.record B) (fun i => (w i).record B))
    (he : 0 < Moor.energy (Evolve.row g.v B) 0) :
    ∃ G, Assembly P B r a b g w G := by
  have hl : (field g w B).move P = field g w B :=
    periodic (hg.loop _) (fun i => (hw i).loop B)
  have hd (x : ℝ) : (field g w B).Valid x := by
    rcases h.cases_at hf x with hh|⟨i,hh⟩
    · exact hh.valid (hg.valid _ _)
    exact hh.valid ((hw i).valid _ _)
  have h₀ := Moor.at_point (h.initial hf) B
  rw [hg.rebuild] at h₀
  have hx : 0 < Moor.energy (Moor.data B (field g w B)) 0 := by
    unfold field
    simpa only [Moor.energy,Amplify.W,Amplify.Y,Amplify.M,Amplify.N,h₀] using he
  obtain ⟨G,hG⟩ := Reduced.global hd hl h.period ⟨_,hx⟩
  exact ⟨G,h,hg,hw,hf,hG.toSolution,World.inverse hG hd⟩

namespace Assembly
variable (h : Assembly P B r a b g w G)
include h

theorem exact_at (hx : neighborhood a b P r i x) :
    (G.record B).Germ ((w i).record B) x := by
  rw [h.record]
  exact h.room.local_eq h.support hx

theorem initial (hx : x ∈ Icc (a i) (b i)) (hy : |y-x| ≤ 4*r) :
    full (w i) (B,y) = full G (B,y) :=
  agree (h.pieces i) h.result (h.exact_at (near hx hy)).symm

theorem cases_at (x : ℝ) :
    (G.record B).Germ (g.record B) x ∨ ∃ i, (G.record B).Germ ((w i).record B) x := by
  rw [h.record]
  exact h.room.cases_at h.support x

theorem origin : (G.record B).Germ (g.record B) 0 := by
  rw [h.record]
  exact h.room.initial h.support

end Assembly

end
end Tidal.Mosaic
