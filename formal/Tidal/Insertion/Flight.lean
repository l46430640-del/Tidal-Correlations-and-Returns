import Tidal.Insertion.Design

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

def escape (X : World) (hg : Solution P g) (hG : Solution P G) (hp : 0 < P) (hΞ : 0 < Ξ)
    (A B ε : ℝ) (f : ℝ → ℝ) (μ : Plane) :=
  {p ∈ Voyage.range P B | ¬Routed P X G (Prescription.path hG hp hΞ A μ p)
    (f (Prescription.origin hg hp hΞ A μ p)) ε}

theorem travels (hG : Solution P G) (hm : 0 < m.twist) (hp : 0 < P)
    (ht : A ≤ E) (F : ℝ) (p₀ : Plane) :
    Voyage.Travels (act (-F) G) (restore F m) E (track hG hp hm A p₀) := by
  intro t hh
  rw [← metric_act hm,show act F (act (-F) G) = G by simpa using revert_act G (-F)]
  exact Voyage.follows hG hp hm _ p₀ _ (ht.trans hh)

theorem flight_budget
    (H : Copy P (act (-F) G) o κ c L r δ R l h Z W V Y T U)
    (hs : Design P r ε S K f l h Z) (hg : Homogeneous.Branch P g)
    (hh : Roots g α β) (hG : Solution P G) (hp : 0 < P) (hΞ : 0 < Ξ)
    (hP : P ≤ B) (hμ : ‖μ‖ ≤ B) (hε : 0 < ε)
    (ht : A ≤ clock o κ o.a) (hR : β⁻¹*exp (-clock o κ o.a) ≤ r)
    (hf : Follows hg.toSolution hG hp hΞ A (clock o κ o.a) (min r 1) (closedBall (0:Launch) B))
    (hb : |increment g Ξ A (clock o κ o.a) μ| ≤ b)
    (hl : Impulse.Limit o κ c M) (hm : Impulse.Fixed (restore F (Reduced.charge Ξ μ)) M)
    (he : volume (Ico 0 P \ K) * ENNReal.ofReal (2*B) ≤ ENNReal.ofReal (ε/2))
    (hd : ENNReal.ofReal (N*δ) * ENNReal.ofReal (2*Impulse.box M (B+b+1)) ≤
      ENNReal.ofReal (ε/2)) :
    volume (escape (act F W) hg.toSolution hG hp hΞ A B ε f μ) ≤ ENNReal.ofReal ε := by
  let η := Prescription.origin hg.toSolution hp hΞ A μ
  let Φ := Prescription.observer hG hp hΞ A μ
  let C := {p ∈ Voyage.range P B | η p ∈ Ico 0 P \ K}
  let D := blocked P (B+b+1) o κ l h T U Φ
  have hm' : 0 < (Reduced.charge Ξ μ).twist := hΞ
  have hc : volume C ≤ ENNReal.ofReal (ε/2) := (hg.labels hh hp hm' A B _).trans he
  have ht' (p) : Voyage.Travels (act (-F) G) (restore F (Reduced.charge Ξ μ)) (clock o κ o.a)
      (Φ p) := travels hG hm' hp ht F p
  have hu : volume D ≤ ENNReal.ofReal (ε/2) :=
    (H.bound hl hm ht' (fun t ht' => (model hG hp hm').lift (ht.trans ht'))).trans
      ((mul_le_mul_of_nonneg_right (length_bound H.batch le_rfl) (by positivity)).trans hd)
  apply le_trans _ ((measure_union_le C D).trans ((add_le_add hc hu).trans
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves])))
  apply measure_mono
  intro p hx
  by_cases h : η p ∈ K
  · apply Or.inr
    by_contra hn
    obtain ⟨⟨n,hp'⟩,hv⟩ := near hg hh hG hΞ hp hP hx.1 hμ ht hR hf hb
    exact hx.2 (H.route hs hG hm.twist (ht' p) hx.1.1 h hp' hv hn)
  exact Or.inl ⟨hx.1,(Voyage.represented hp _).1,h⟩

end
end Tidal.Insertion
