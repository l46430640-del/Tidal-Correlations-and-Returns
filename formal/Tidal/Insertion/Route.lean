import Tidal.Insertion.Loss
import Tidal.Prescription.Geometry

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
variable {N : ℕ} {l h : Fin N → ℝ} {i : Fin N} {Y : Fin N → World}
  {Z : Fin N → Option (Set ℝ)} {U : Fin N → Set ℝ} {T : Fin N → ℝ} {J : Set ℝ}
  {α β : ℝ}
open Pilot Island
open scoped ENNReal
variable {p₀ : Plane} {γ : ℝ → Plane} {n : ℤ} {M : ℝ} {u₀ : ℝ → ℝ}
open Prescription
variable {Φ : Plane → ℝ → Plane} {f : ℝ → ℝ} {K S : Set ℝ} {q : ℝ} {μ : Plane}
  {Ξ : ℝ} {hp : 0 < P} {hΞ : 0 < Ξ}
namespace Copy
variable (H : Copy P (act (-F) G) o κ c L r δ R l h Z W V Y T U)
include H

theorem arcs : Arcs (region U Z) ∧ region U Z ⊆ Ico 0 P ∧ Kasner G (region U Z) := by
  have ha := (Prescription.arcs H.batch).1
  have hc : IsCompact (region U Z) := by
    obtain ⟨_,_,_,he⟩ := ha
    rw [he]; exact isCompact_iUnion fun _ => isCompact_Icc
  have hu : ∀ x ∈ region U Z, x ∈ Ico 0 P ∧ Terminal G x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    cases hj : Z i with
    | none => simp [part,hj] at hi
    | some J =>
      simp [part,hj] at hi
      have hx' := (H.batch.changed hj).closed.2.2 hi
      have ht := (refuge H.solution (H.shelter hj hi)).1
      exact ⟨Ioo_subset_Ico_self (H.room.fit i ⟨by linarith [hx'.1,H.room.margin],
        by linarith [hx'.2,H.room.margin]⟩),⟨ht.ordered,ht.regular,ht.tends⟩⟩
  exact ⟨ha,fun _ hx => (hu _ hx).1,Ends.kasner (fun _ hx => (hu _ hx).2) hc⟩

theorem success (hs : Design P r ε S K f l h Z) (hx : x ∈ K)
    (he : x ∉ ⋃ i, Icc (l i) (h i) \ U i) :
    Successful (act F W) G (region U Z) x (f x) ε := by
  obtain ⟨i,hi,hf⟩ := hs.assign _ hx
  have hx' : x ∈ U i := of_not_not fun hn => he (mem_iUnion.mpr ⟨i,
    ⟨by linarith only [hi.1,hs.margin],by linarith only [hi.2,hs.margin]⟩,hn⟩)
  rcases hf with ⟨h₀,h₁⟩|⟨hq,J,hj,hu⟩
  · refine .inl ⟨h₀,?_⟩
    have hu : Icc (l i) (h i) ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith only [hi.1,hs.margin]) (by linarith only [hi.2,hs.margin])
    filter_upwards [hu] with y hy
    have ht := tail H.batch.radial.toSolution H.solution (H.retained h₁ hy) F
    rwa [show act F (act (-F) G) = G by simpa using revert_act G (-F)] at ht
  have hh := H.normal hx'
  rw [hj] at hh
  exact .inr ⟨hq,mem_iUnion.mpr ⟨i,by simpa [part,hj] using hx'⟩,hu _ hh.2⟩

theorem normals (hs : Design P r ε S K f l h Z)
    (hd : N*δ ≤ ε/2) (he : volume (Ico 0 P \ K) ≤ ENNReal.ofReal (ε/2)) (hε : 0 < ε) :
    volume {x ∈ Ico 0 P | ¬Successful (act F W) G (region U Z) x (f x) ε} ≤ ENNReal.ofReal ε := by
  apply le_trans _ (show ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal ε by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves])
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add he
    ((measure_iUnion_fintype_le _ _).trans (length_bound H.batch hd))))
  apply measure_mono
  rintro x ⟨hx,hn⟩
  by_cases hk : x ∈ K
  · exact Or.inr (of_not_not fun hu => hn (H.success hs hk hu))
  exact Or.inl ⟨hx,hk⟩

theorem route (hs : Design P r ε S K f l h Z) (hG : Solution P G)
    (hm : 0 < m.twist) (hf : Voyage.Travels (act (-F) G) m (clock o κ o.a) (Φ p₀))
    (hp : p₀ ∈ Pilot.cell P 0) (hy : y ∈ K)
    (hx : |Φ p₀ (clock o κ o.a) 0+n • P-y| ≤ 2*r)
    (hb : |Φ p₀ (clock o κ o.a) 1| ≤ B)
    (he : p₀ ∉ blocked P B o κ l h T U Φ) :
    Routed P (act F W) G (fun t => Φ p₀ t 0) (f y) ε := by
  obtain ⟨i,hi,hi'⟩ := hs.assign _ hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hz : Φ p₀ (clock o κ o.a) 0+n • P ∈ Icc (l i+2*r) (h i-2*r) :=
    ⟨by linarith only [h₁,hi.1],by linarith only [h₂,hi.2]⟩
  rcases hi' with ⟨h₀,h₃⟩|⟨hq,J,hj,hu⟩
  · exact .inl ⟨h₀,restore_tail H.batch.radial.toSolution hG (H.stays h₃ hm hf hz)⟩
  obtain ⟨v,hv,hv'⟩ := H.land hj hm hf hp hb hz he
  exact .inr ⟨hq,v,recovers hv',hu _ hv⟩

end Copy

end
end Tidal.Insertion
