import Tidal.Insertion.Arrival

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
variable {Φ : Plane → ℝ → Plane}

def blocked (P B : ℝ) (o : Turn.Orbit) (κ : ℝ) (l h T : ι → ℝ)
    (U : ι → Set ℝ) (Φ : Plane → ℝ → Plane) :=
  ⋃ i, miss P (Icc (l i) (h i) \ U i) (fun p => Φ p (clock o κ (T i)))
    {p | |Φ p (clock o κ o.a) 1| ≤ B ∧ lands P (Icc (l i) (h i)) (Φ p (clock o κ o.a) 0)}

def Routed (P : ℝ) (W G : World) (a : ℝ → ℝ) (q ε : ℝ) :=
  (q = 0 ∧ Stays P W G a) ∨ (1 ≤ q ∧ ∃ v, Fall G a v ∧ |v-q| < ε)

namespace Copy
variable (H : Copy P G o κ c L r δ R l h Z W V Y T U)
include H

theorem bound (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed m M)
    (hf : ∀ p, Voyage.Travels G m (clock o κ o.a) (Φ p))
    (ha : ∀ t ≥ clock o κ o.a, Lift P (fun p => Φ p t)) :
    volume (blocked P B o κ l h T U Φ) ≤
      (∑ i, volume (Icc (l i) (h i) \ U i)) * ENNReal.ofReal (2*Impulse.box M B) := by
  have ht (i) : clock o κ o.a ≤ clock o κ (T i) := by
    cases hj : Z i with
    | none => rw [(H.batch.retained hj).2.1]
    | some J => exact time_mono le_rfl (H.batch.changed hj).later.le κ
  refine Pilot.losses H.room.period (fun i => ha _ (ht i)) (fun i p hp => ?_)
  obtain ⟨_,⟨hb,n,hx⟩,m',he⟩ := hp
  cases hj : Z i with
  | none => rw [(H.batch.retained hj).2.2,sdiff_self] at he; exact False.elim he
  | some J =>
    have hu : Voyage.Travels G m (clock o κ o.a) (fun t => Φ p t+jump P n) :=
      fun _ h => (hf p _ h).shift (Pilot.valid H.solution hm.twist) n
    simpa using H.momentum_bound hj hl hm hu hx (B := B) (by simpa)

theorem land (hj : Z i = some J) (hm : 0 < m.twist)
    (hf : Voyage.Travels G m (clock o κ o.a) (Φ p₀)) (hp : p₀ ∈ Pilot.cell P 0)
    (hb : |Φ p₀ (clock o κ o.a) 1| ≤ B)
    (hx : Φ p₀ (clock o κ o.a) 0+n • P ∈ Icc (l i+2*r) (h i-2*r))
    (he : p₀ ∉ blocked P B o κ l h T U Φ) :
    ∃ q ∈ J, Fall G (fun t => Φ p₀ t 0) q := by
  have hu : Voyage.Travels G m (clock o κ o.a) (fun t => Φ p₀ t+jump P n) :=
    fun _ h => (hf _ h).shift (Pilot.valid H.solution hm) n
  have ht := time_mono le_rfl (H.batch.changed hj).later.le κ
  apply falling H.solution hm (fun _ ht' => hf _ (ht.trans ht')) (n := n)
  apply H.shelter hj
  by_contra hn
  exact he (mem_iUnion.mpr ⟨i,hp,⟨hb,n,by linarith only [hx.1,H.room.margin],
    by linarith only [hx.2,H.room.margin]⟩,n,H.carries hj hm hu hx,hn⟩)

end Copy

end
end Tidal.Insertion
