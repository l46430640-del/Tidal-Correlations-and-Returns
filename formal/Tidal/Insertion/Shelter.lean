import Tidal.Insertion.Copy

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
variable {ι : Type} [Fintype ι] {l h : ι → ℝ} {i : ι} {Y : ι → World}
  {Z : ι → Option (Set ℝ)} {U : ι → Set ℝ} {T : ι → ℝ} {J : Set ℝ}
  {α β : ℝ}
open Pilot Island
open scoped ENNReal
variable {p₀ : Plane} {γ : ℝ → Plane} {n : ℤ} {M : ℝ} {u₀ : ℝ → ℝ}
namespace Copy
variable (H : Copy P G o κ c L r δ R l h Z W V Y T U)
include H

theorem initial (hx : x ∈ Icc (l i) (h i)) (hy : |y-x| ≤ 4*r) :
    full (Y i) (clock o κ o.a,y) = full G (clock o κ o.a,y) :=
  (H.batch.joined.initial hx hy).trans (H.inner i y
    ⟨by linarith only [hx.1,(abs_le.mp hy).1],by linarith only [hx.2,(abs_le.mp hy).2]⟩)

theorem transfer (hj : Z i = some J)
    (hx : x ∈ Icc (l i) (h i)) (hy : |y-x| ≤ r) :
    ((Y i).record (clock o κ (T i))).Germ (G.record (clock o κ (T i))) y := by
  have hi := H.batch.changed hj
  apply forward (H.batch.left.scale two_pos) (H.batch.joined.pieces i) H.solution
    (H.batch.speed hi) (fun _ h => H.initial hx h)
    (right_mem_Icc.mpr (time_mono le_rfl hi.later.le _))
  linarith only [H.batch.short,H.batch.left.pos (clock o κ (T i)),H.room.margin,hy]

theorem shelter (hj : Z i = some J) (hx : x ∈ U i) :
    Refuge (clock o κ (T i)) J G x := by
  have hi := H.batch.changed hj
  obtain ⟨_,_,_,ρ,C,_,_,_,_,hc,_,_,hr,hp,hw⟩ := hi.model
  obtain ⟨z,W,⟨v,N,b₀,hv,hreg,hj'⟩,hz,he⟩ := hp.protect _ hx
  refine ⟨z,ρ,C,W,⟨hc,hreg,hv.model.exact,hv.model.inverse,v,N,b₀,hv.limit,hj'⟩,hz,fun y hy => ?_⟩
  have hh := H.transfer hj (hp.subset hx) (hy.trans hr)
  rw [World.inverse hw hp.valid] at hh
  exact hh.symm.trans (he y hy)

theorem retained (hi : Z i = none) (hx : x ∈ Icc (l i) (h i)) :
    Tail W G (fun _ => x) := by
  filter_upwards [eventually_ge_atTop (clock o κ o.a)] with t ht
  refine shield H.batch.left H.batch.radial.toSolution H.solution
    (fun _ hv y => (H.batch.radial.speed_eq hv.1 y).le) (fun y hy => ?_) ht
  rw [← (H.batch.retained hi).1]
  exact H.initial hx (by linarith only [hy,H.batch.short,H.room.margin])

theorem normal (hx : x ∈ U i) : Normal W G x (Z i) := by
  cases hi : Z i with
  | none =>
    rw [(H.batch.retained hi).2.2] at hx
    exact H.retained hi hx
  | some J => exact refuge H.solution (H.shelter hi hx)

end Copy

theorem tail (hg : Solution L W) (hG : Solution P G) (he : Tail W G u₀) (F : ℝ) :
    Tail (act F W) (act F G) u₀ :=
  he.mono fun _ hy => act_germ hg hG hy F

end
end Tidal.Insertion
