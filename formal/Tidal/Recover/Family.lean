import Tidal.Recover.Strip

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Recover
noncomputable section
open scoped NNReal

open Real Weighted Weaver Evolve Turn Landing
open Collar hiding cut
open scoped ContDiff ENat
variable {A B H t u s x κ θ c P a b δ r C ε q : ℝ} {k j m : ℕ} {o : Orbit}
  {F G : Scalar} {g : Quadrature.World} {p : Piece} {K J : Set ℝ}
open Tiling
variable {Y σ : ℕ → ℝ} {S : Bounds.Scale ℕ}

def Family (o : Orbit) (κ c θ a b P δ : ℝ) (k m : ℕ) (q : ℝ) (J : Set ℝ)
    (Y : ℕ → ℝ) (S : Bounds.Scale ℕ) :=
  ∃ R B, 0 < R ∧ ∀ᶠ i in atTop, ∃ p K g,
    Replacement o κ (exp κ) c (Y i) θ a b P (width a b (clock o κ (Y i))) δ (S.size B i)
      (S.size (-R) i) (S.size R i) (S.size (-1) i) m q J p K ∧
    Quadrature.Through P (clock o κ (Y i)) p g ∧ Strip o κ c θ (Y i) k g

theorem family (hc : Chosen o κ (exp κ) m q Y σ S) (hk : k ≤ j) (hm : k+10 ≤ m)
    (hab : a < b) (h : Moor.Returns o κ c θ a b P δ j m q J Y S) :
    Family o κ c θ a b P δ k m q J Y S := by
  obtain ⟨R,B,hR,hh⟩ := h
  obtain ⟨D,hd⟩ := low o κ c θ k
  have ht := hc.data.late
  have hg := ht.top.eventually hd.small
  have he := ht.upper B one_pos
  have ha := ht.top.eventually (eventually_ge_atTop 0)
  rw [hc.index] at hg he ha
  refine ⟨R,B,hR,?_⟩
  filter_upwards [hh,hg,he,ha,hc.actual] with i hi h₁ h₂ h₃ h₄
  obtain ⟨p,K,v,hp,hv,hu⟩ := hi
  obtain ⟨g,hg,rfl⟩ := Quadrature.extend hp.valid hp.loop hv
  rw [one_mul] at h₂
  exact ⟨p,K,g,hp,hg,hd.strip h₄.1 h₃ h₁ (mesh hab _).width (upper hab _)
    (S.pos B i).le h₂ hm hg hp.small (fun u h x j => (hu u h x j).lower hk)⟩

theorem recovery (h : Generic.Survey o C) (hp : exp κ*P = 2*π) (k : ℕ) :
    ∃ m, 4 ≤ m ∧ Even m ∧ k+10 ≤ m ∧ ∀ q, 1 < q → ∃ Y σ S,
      Chosen o κ (exp κ) m q Y σ S ∧ Tendsto Y atTop atTop ∧
      ∀ (a b θ : ℝ), a < b → b-a ≤ P → (∀ x ∈ Icc a b, sin (θ+exp κ*x) ≠ 0) →
      ∀ J, IsOpen J → q ∈ J → ∀ c δ, 0 < δ → δ < 1 →
        Family o κ c θ a b P δ k m q J Y S := by
  obtain ⟨m,hm,he,hj,hr⟩ := Moor.return_strip h hp (k+8)
  refine ⟨m,hm,he,by omega,fun q hq => ?_⟩
  obtain ⟨Y,σ,S,hc,hy,hh⟩ := hr q hq
  exact ⟨Y,σ,S,hc,hy,fun a b θ hab hf hθ J ho hj' c δ hδ hd =>
    family hc (by omega) (by omega) hab (hh a b θ hab hf hθ J ho hj' c δ hδ hd)⟩

end
end Tidal.Recover
