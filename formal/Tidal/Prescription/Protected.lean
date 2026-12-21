import Tidal.Prescription.Design
import Tidal.Voyage.Circle

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}
open Quadrature Reduced Pilot Island Landing
variable {g G : World} {W : Fin N → World} {D : Fin N → Set ℝ} {T : Fin N → ℝ}
  {o : Turn.Orbit} {s c δ B M A : ℝ} {R : ℝ → ℝ} {m : Charge} {p : Plane}
  {α : Plane → Plane} {β : ℝ → Plane} {n : ℤ} {L : Set Plane}

def part (D : Fin N → Set ℝ) (Z : Fin N → Option (Set ℝ)) (i : Fin N) :=
  if Z i = none then ∅ else D i
def region (D : Fin N → Set ℝ) (Z : Fin N → Option (Set ℝ)) := ⋃ i, part D Z i

def Successful (g G : World) (E : Set ℝ) (x q ε : ℝ) :=
  (q = 0 ∧ ∀ᶠ y in 𝓝 x, Tail g G (fun _ => y)) ∨
    (1 ≤ q ∧ x ∈ E ∧ |parameter G x-q| < ε)

def Received (g G : World) (α : ℝ → ℝ) (q ε : ℝ) :=
  (q = 0 ∧ Tail g G α) ∨
    (1 ≤ q ∧ ∃ v, Fall G α v ∧ |v-q| < ε)

theorem finite_union (h : ∀ i, Arcs (D i)) : Arcs (⋃ i, D i) := by
  choose n l r he using h
  let I := Σ i, Fin (n i)
  let E := (Fintype.equivFin I).symm
  refine ⟨_,fun i => l (E i).1 (E i).2,fun i => r (E i).1 (E i).2,?_⟩
  ext x
  simp only [mem_iUnion,he]
  constructor
  · rintro ⟨i,j,hx⟩
    obtain ⟨k,hk⟩ := E.surjective ⟨i,j⟩
    exact ⟨k,by rw [hk]; exact hx⟩
  rintro ⟨k,hk⟩
  exact ⟨_,_,hk⟩

variable (H : Batch o κ c θ P s r δ R a b Z g G W T D)
include H

theorem arcs : Arcs (region D Z) ∧ region D Z ⊆ Ico 0 P ∧ Kasner G (region D Z) := by
  have hh (i) : Arcs (part D Z i) ∧ part D Z i ⊆ Ico 0 P ∧ Ends G (part D Z i) := by
    cases hi : Z i with
    | none =>
      simp only [part,hi,if_true]
      exact ⟨⟨0,fun _ => 0,fun _ => 0,by simp⟩,empty_subset _,by simp [Ends]⟩
    | some J =>
      simp [part,hi]
      have h₀ := H.endings hi
      refine ⟨h₀.1,fun x hx => ?_,h₀.2.terminal⟩
      have hx' := (H.changed hi).closed.2.2 hx
      exact Ioo_subset_Ico_self (H.joined.room.fit i ⟨by linarith [hx'.1,H.joined.room.margin],
        by linarith [hx'.2,H.joined.room.margin]⟩)
  have ha : Arcs (region D Z) := finite_union fun i => (hh i).1
  have hk : IsCompact (region D Z) := by
    obtain ⟨n,l,r,he⟩ := ha
    rw [he]; exact isCompact_iUnion fun _ => isCompact_Icc
  refine ⟨ha,iUnion_subset fun i => (hh i).2.1,Ends.kasner ?_ hk⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  exact (hh i).2.2 x hi

theorem length_bound (hd : N*δ ≤ ε) :
    ∑ i, volume (Icc (a i) (b i) \ D i) ≤ ENNReal.ofReal ε := by
  apply (Finset.sum_le_sum fun i _ => H.deleted i).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hd

theorem protected_normal (h : Design P r ε U K f a b Z) (hx : x ∈ K)
    (he : x ∉ ⋃ i, Icc (a i) (b i) \ D i) :
    Successful g G (region D Z) x (f x) ε := by
  obtain ⟨i,hi,hf⟩ := h.assign _ hx
  have hx' : x ∈ D i := of_not_not fun hn => he (mem_iUnion.mpr ⟨i,
    ⟨by linarith only [hi.1,h.margin],by linarith only [hi.2,h.margin]⟩,hn⟩)
  rcases hf with ⟨h₀,h₁⟩|⟨hq,J,hj,hu⟩
  · refine .inl ⟨h₀,?_⟩
    have hu : Icc (a i) (b i) ∈ 𝓝 x :=
      Icc_mem_nhds (by linarith only [hi.1,h.margin]) (by linarith only [hi.2,h.margin])
    filter_upwards [hu] with y hy
    exact (eventually_ge_atTop (clock o κ s)).mono fun _ ht => H.radial_tail h₁ hy ht
  have hh := H.normal hx'
  rw [hj] at hh
  exact .inr ⟨hq,mem_iUnion.mpr ⟨i,by simpa [part,hj] using hx'⟩,hu _ hh.2⟩

theorem normal_budget (h : Design P r ε U K f a b Z) (hd : N*δ ≤ ε)
    (he : volume (Ico 0 P \ K) ≤ e) :
    volume {x ∈ Ico 0 P | ¬Successful g G (region D Z) x (f x) ε} ≤ e + ENNReal.ofReal ε := by
  apply le_trans _ ((measure_union_le _ _).trans (add_le_add he
    ((measure_iUnion_fintype_le _ _).trans (length_bound H hd))))
  apply measure_mono
  rintro x ⟨hx,hn⟩
  by_cases hk : x ∈ K
  · exact Or.inr (of_not_not fun hu => hn (protected_normal H h hk hu))
  exact Or.inl ⟨hx,hk⟩

theorem protected_passenger (h : Design P r ε U K f a b Z) (hy : y ∈ K)
    (hm : 0 < m.twist) (hf : Voyage.Travels G m (clock o κ s) β)
    (hb : β (clock o κ s) = α p) (hx : |α p 0+n • P-y| ≤ 2*r)
    (hc : p ∈ Pilot.cell P 0) (hp : p ∈ L) (he : p ∉ H.misses hm α L) :
    Received g G (fun t => β t 0) (f y) ε := by
  obtain ⟨i,hi,hi'⟩ := h.assign _ hy
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  have hh := H.passenger (i := i) (n := n) hm hf hb
    ⟨by linarith only [h₁,hi.1],by linarith only [h₂,hi.2]⟩ hc hp he
  rcases hi' with ⟨h₀,h₃⟩|⟨hq,J,hj,hu⟩
  · rw [h₃] at hh
    exact .inl ⟨h₀,hh⟩
  rw [hj] at hh
  obtain ⟨v,hv,hv'⟩ := hh
  exact .inr ⟨hq,v,hv',hu _ hv⟩

end
end Tidal.Prescription
