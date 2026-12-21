import Tidal.Mosaic.Batch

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
open LocalWave (Wave)
open Realize
variable {W : Wave} {z ρ : ℝ}

structure Model (A ρ C : ℝ) (J : Set ℝ) (W : Wave) : Prop where
  positive : 0 < C
  regular : RegularOn A ρ W
  exact : ∀ x, |x| ≤ ρ → ∀ t ≥ A, W.At A t x
  inverse : ∀ x, |x| ≤ ρ → ∀ t ≥ A, LocalWave.inverse (W.y t x) ≤ C
  final : ∃ v N b, Endpoint.Settles W (interval ρ) v N b ∧ ∀ x ∈ interval ρ, v x ∈ J

def Refuge (A : ℝ) (J : Set ℝ) (G : World) (x : ℝ) :=
  ∃ z ρ C W, Model A ρ C J W ∧ |x-z| + 2*(C*exp (-A)) < ρ ∧
    ∀ y, |y-x| ≤ 2*(C*exp (-A)) →
      (G.record A).Germ ((Collar.trace W A).move (-z)) y

def Arcs (K : Set ℝ) :=
  ∃ (N : ℕ) (a b : Fin N → ℝ), K = ⋃ i, Icc (a i) (b i)

omit [Fintype ι] in
theorem Selected.closed (h₀ : Selected o κ c θ P s r l h δ t J K G) :
    Arcs K ∧ IsCompact K ∧ K ⊆ Icc l h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hh,_⟩ := h₀.model
  obtain ⟨n,_,he,_⟩ := hh.charts
  refine ⟨?_,hh.compact,hh.subset⟩
  rw [he]
  simp only [Tiling.islands,Finset.mem_univ,iUnion_true,Tiling.block]
  exact ⟨n,_,_,rfl⟩

namespace Batch
variable (H : Batch o κ c θ P s r δ R a b Z g G w T U)
include H

theorem speed (hi : Selected o κ c θ P s r (a i) (b i) δ (T i) J (U i) (w i)) :
    ∀ u ∈ Icc (clock o κ s) (clock o κ (T i)), ∀ y, AreaWave.a (w i).v (u,y) ≤ 2*rays g u :=
  H.radial.range (H.joined.pieces i) hi.strip le_rfl hi.small (time_mono le_rfl H.time _) le_rfl

theorem transfer (hi : Selected o κ c θ P s r (a i) (b i) δ (T i) J (U i) (w i))
    (hx : x ∈ Icc (a i) (b i)) (hy : |y-x| ≤ r) :
    ((w i).record (clock o κ (T i))).Germ (G.record (clock o κ (T i))) y := by
  apply Reduced.forward (H.left.scale two_pos) (H.joined.pieces i) H.joined.result (H.speed hi)
    (fun _ h => H.joined.initial hx h) (right_mem_Icc.mpr (time_mono H.time hi.later.le _))
  linarith only [H.short,H.left.pos (clock o κ (T i)),H.joined.room.margin,hy]

theorem shelter (hi : Selected o κ c θ P s r (a i) (b i) δ (T i) J (U i) (w i))
    (hx : x ∈ U i) : Refuge (clock o κ (T i)) J G x := by
  obtain ⟨_,_,_,ρ,C,_,_,_,_,hc,_,_,hr,hp,hw⟩ := hi.model
  obtain ⟨z,W,⟨v,N,b₀,hv,hreg,hj⟩,hz,he⟩ := hp.protect _ hx
  refine ⟨z,ρ,C,W,⟨hc,hreg,hv.model.exact,hv.model.inverse,v,N,b₀,hv.limit,hj⟩,hz,fun y hy => ?_⟩
  have hh := H.transfer hi (hp.subset hx) (hy.trans hr)
  rw [World.inverse hw hp.valid] at hh
  exact hh.symm.trans (he y hy)

theorem retained (hi : Z i = none) : w i = g ∧ T i = s ∧ U i = Icc (a i) (b i) := by
  rcases H.arcs i with hh|⟨_,he,_⟩
  · exact hh.2
  simp [hi] at he

theorem changed (hi : Z i = some J) :
    Selected o κ c θ P s r (a i) (b i) δ (T i) J (U i) (w i) := by
  rcases H.arcs i with hh|⟨_,he,h⟩
  · simp [hi] at hh
  cases Option.some.inj (hi.symm.trans he)
  exact h

theorem radial_tail (hi : Z i = none) (hx : x ∈ Icc (a i) (b i)) (ht : clock o κ s ≤ u) :
    (g.record u).Germ (G.record u) x := by
  have hh := H.joined.fixed H.left (i := i) (A := u) (fun _ hv z => by
    rw [(H.retained hi).1]
    exact (H.radial.speed_eq ((time_mono le_rfl H.time _).trans hv.1) z).le)
    (by linarith only [H.short,H.joined.room.margin]) hx ht
  rwa [(H.retained hi).1] at hh

end Batch

end
end Tidal.Mosaic
