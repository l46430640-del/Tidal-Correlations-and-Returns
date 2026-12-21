import Tidal.Insertion.Carry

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
def Stays (P : ℝ) (W G : World) (u : ℝ → ℝ) :=
  ∃ n : ℤ, Tail W G (fun t => u t+n • P) ∧
    ∃ y ∈ Ioo 0 P, Tendsto (fun t => u t+n • P) atTop (𝓝 y)

theorem restore_tail (hw : Solution L W) (hg : Solution P G)
    (he : Stays P W (act (-F) G) u₀) :
    Stays P (act F W) G u₀ := by
  obtain ⟨n,hh,hu⟩ := he
  refine ⟨n,?_,hu⟩
  have ht := tail hw (law hg (-F)) hh F
  rwa [show act F (act (-F) G) = G by simpa using revert_act G (-F)] at ht

theorem recovers {q : ℝ} (h : Fall (act (-F) G) u₀ q) :
    Fall G u₀ q := by
  refine ⟨h.ordered,h.limit,?_,?_,h.defined,h.scalar⟩
  · have he : deriv (Island.height (act (-F) G) u₀) = deriv (Island.height G u₀) := by
      funext t
      exact deriv_add_const (f := Island.height G u₀) (-F)
    rw [← he]
    exact h.rate
  obtain ⟨B,hB⟩ := h.grows
  refine ⟨B,fun s hs t ht hh => ?_⟩
  have hu := hB hs ht hh
  rw [Island.length,Island.length,sqrt_lt_sqrt_iff (exp_pos _).le,exp_lt_exp] at hu ⊢
  exact (add_lt_add_iff_right (-F)).mp hu

namespace Copy
variable (H : Copy P G o κ c L r δ R l h Z W V Y T U)
include H

theorem follows_reference (hi : Z i = none) (hm : 0 < m.twist)
    (hf : Voyage.Travels G m (clock o κ o.a) γ)
    (hx : γ (clock o κ o.a) 0 ∈ Icc (l i) (h i)) :
    Tail W G (fun t => γ t 0) ∧ Voyage.Travels W m (clock o κ o.a) γ := by
  have hv (t : ℝ) : ∀ s ∈ Icc (clock o κ o.a) t, ∀ y, AreaWave.a (Y i).v (s,y) ≤ rays W s := by
    rw [(H.batch.retained hi).1]
    exact fun _ hs y => (H.batch.radial.speed_eq hs.1 y).le
  have hd (t) := H.observer H.batch.left hm (fun _ ht => hf _ ht.1)
    (hv t) (by linarith only [H.batch.short,H.room.margin]) hx
  rw [← (H.batch.retained hi).1]
  exact ⟨(eventually_ge_atTop _).mono fun _ ht => (hd _).1 _ (right_mem_Icc.mpr ht),
    fun _ ht => (hd _).2 _ (right_mem_Icc.mpr ht)⟩

theorem stays (hi : Z i = none) (hm : 0 < m.twist)
    (hf : Voyage.Travels G m (clock o κ o.a) γ)
    (hx : γ (clock o κ o.a) 0+n • P ∈ Icc (l i+2*r) (h i-2*r)) :
    Stays P W G (fun t => γ t 0) := by
  let u := fun t => γ t+jump P n
  have hu : Voyage.Travels G m (clock o κ o.a) u := fun _ ht =>
    (hf _ ht).shift (Pilot.valid H.solution hm) n
  have hh : u (clock o κ o.a) 0 ∈ Icc (l i) (h i) :=
    ⟨by simpa [u] using (show l i ≤ γ (clock o κ o.a) 0+n • P by linarith [hx.1,H.room.margin]),
      by simpa [u] using (show γ (clock o κ o.a) 0+n • P ≤ h i by linarith [hx.2,H.room.margin])⟩
  obtain ⟨ht,hs⟩ := H.follows_reference hi hm hu hh
  have he := Voyage.destination H.batch.radial hm H.batch.left hs
  refine ⟨n,ht,Voyage.position u,H.room.fit i ?_,he.1⟩
  obtain ⟨ha,hb⟩ := abs_le.mp (he.2 _ le_rfl)
  exact ⟨by linarith only [H.batch.short,H.room.margin,hh.1,hb],
    by linarith only [H.batch.short,H.room.margin,hh.2,ha]⟩

end Copy

end
end Tidal.Insertion
