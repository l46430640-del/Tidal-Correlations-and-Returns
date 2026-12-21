import Tidal.Insertion.Shelter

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

theorem observer {Q S : ℝ → ℝ} (hr : Remaining Q S)
    (hm : 0 < m.twist) (hf : Flies G m (clock o κ o.a) A γ)
    (hv : ∀ t ∈ Icc (clock o κ o.a) A, ∀ y, AreaWave.a (Y i).v (t,y) ≤ S t)
    (hh : 2*Q (clock o κ o.a) ≤ 4*r) (hx : γ (clock o κ o.a) 0 ∈ Icc (l i) (h i)) :
    WithObserver (Y i) G (clock o κ o.a) A γ ∧ Flies (Y i) m (clock o κ o.a) A γ := by
  have hh' := (comparison hr (H.batch.joined.pieces i) H.solution
    H.batch.joined.room.period H.room.period hm hv
    (p₀ := γ (clock o κ o.a)) (fun _ hy => H.initial hx (hy.trans hh))).1
  have hu : WithObserver (Y i) G (clock o κ o.a) A γ := by
    intro t ht
    rw [← hf.unique H.solution H.room.period hm ht]
    exact hh' t ht
  refine ⟨hu,fun t ht => ?_⟩
  unfold Flight
  rw [drive_eq (H.batch.joined.pieces i) H.solution hm (hu t ht)]
  exact hf t ht

theorem follows (hj : Z i = some J)
    (hm : 0 < m.twist) (hf : Voyage.Travels G m (clock o κ o.a) γ)
    (hx : γ (clock o κ o.a) 0 ∈ Icc (l i) (h i)) :
    Flies (Y i) m (clock o κ o.a) (clock o κ (T i)) γ :=
  (H.observer (H.batch.left.scale two_pos) hm (fun _ ht => hf _ ht.1)
    (H.batch.speed (H.batch.changed hj)) (by linarith only [H.batch.short]) hx).2

theorem carries (hj : Z i = some J) (hm : 0 < m.twist)
    (hf : Voyage.Travels G m (clock o κ o.a) γ)
    (hx : γ (clock o κ o.a) 0 ∈ Icc (l i+2*r) (h i-2*r)) :
    γ (clock o κ (T i)) 0 ∈ Icc (l i) (h i) := by
  have hi := H.batch.changed hj
  have hh := H.follows hj hm hf
    ⟨by linarith only [hx.1,H.room.margin],by linarith only [hx.2,H.room.margin]⟩
  have hu := flight (H.batch.left.scale two_pos) (Pilot.valid (H.batch.joined.pieces i) hm)
    (H.batch.speed hi) hh (right_mem_Icc.mpr (time_mono le_rfl hi.later.le _))
  obtain ⟨hu,hv⟩ := abs_le.mp hu
  exact ⟨by linarith only [hu,hx.1,H.batch.short,H.batch.left.pos (clock o κ (T i))],
    by linarith only [hv,hx.2,H.batch.short,H.batch.left.pos (clock o κ (T i))]⟩

theorem momentum_bound (hj : Z i = some J) (hl : Impulse.Limit o κ c M)
    (hm : Impulse.Fixed m M) (hf : Voyage.Travels G m (clock o κ o.a) γ)
    (hx : γ (clock o κ o.a) 0 ∈ Icc (l i) (h i)) (hb : |γ (clock o κ o.a) 1| ≤ B) :
    |γ (clock o κ (T i)) 1| ≤ Impulse.box M B := by
  have hi := H.batch.changed hj
  apply Impulse.compact hl hm (H.batch.joined.pieces i) hi.strip le_rfl le_rfl hi.later.le
    le_rfl _ hb
  intro v hv
  exact H.follows hj hm.twist hf hx _ ⟨time_mono le_rfl hv.1 _,time_mono hv.1 hv.2 _⟩

end Copy

end
end Tidal.Insertion
