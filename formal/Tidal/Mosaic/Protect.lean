import Tidal.Mosaic.Assembly

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Mosaic
noncomputable section
open scoped NNReal

open Real Collar Quadrature Reduced
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {i j : ι}
  {P r x y A B E C s t u κ c θ : ℝ} {d e : Piece} {f : ι → Piece}
  {G g : World} {w : ι → World} {o : Turn.Orbit} {k : ℕ} {R V : ℝ → ℝ}
open Horizon Pilot
variable {m : Charge} {p : Plane}

namespace Assembly
variable (h : Assembly P B r a b g w G)
include h

theorem fixed (hr : Remaining R V)
    (hv : ∀ s ∈ Icc B A, ∀ y, AreaWave.a (w i).v (s,y) ≤ V s)
    (hR : R B ≤ 4*r) (hx : x ∈ Icc (a i) (b i)) (ht : B ≤ A) :
    ((w i).record A).Germ (G.record A) x :=
  shield hr (h.pieces i) h.result hv (fun _ hy => h.initial hx (hy.trans hR)) ht

theorem observer (hr : Remaining R V) (hm : 0 < m.twist)
    (hv : ∀ s ∈ Icc B A, ∀ y, AreaWave.a (w i).v (s,y) ≤ V s)
    (hR : 2*R B ≤ 4*r) (hx : p 0 ∈ Icc (a i) (b i)) :
    WithObserver (w i) G B A (track h.result h.room.period hm B p) ∧
      EqOn (track h.result h.room.period hm B p) (track (h.pieces i) h.room.period hm B p)
        (Icc B A) :=
  comparison hr (h.pieces i) h.result h.room.period h.room.period hm hv
    (fun _ hy => h.initial hx (hy.trans hR))

theorem covered (hr : Remaining R V) (hm : 0 < m.twist)
    (hv : ∀ s ∈ Icc B A, ∀ y, AreaWave.a (w i).v (s,y) ≤ V s)
    (hR : 2*R B ≤ 4*r) (ht : B ≤ A)
    (hx : p 0 ∈ Icc (a i+R B) (b i-R B)) :
    track h.result h.room.period hm B p A 0 ∈ Icc (a i) (b i) := by
  have he : p 0 ∈ Icc (a i) (b i) :=
    ⟨by linarith only [hr.pos B,hx.1],by linarith only [hr.pos B,hx.2]⟩
  rw [(h.observer hr hm hv hR he).2 (right_mem_Icc.mpr ht)]
  have hh := Reduced.flight hr (Pilot.valid (h.pieces i) hm) hv
    (track_flies (h.pieces i) h.room.period hm A p) (right_mem_Icc.mpr ht)
  rw [launch] at hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  exact ⟨by linarith only [hl,hx.1,hr.pos A],by linarith only [hu,hx.2,hr.pos A]⟩

end Assembly

end
end Tidal.Mosaic
