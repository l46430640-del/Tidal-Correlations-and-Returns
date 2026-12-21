import Tidal.Moor.Return

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}
open Landing Tiling
variable {t₁ H L : ℝ}
variable {Y σ : ℕ → ℝ} {S : Bounds.Scale ℕ}

def Returns (o : Turn.Orbit) (κ c θ a b P δ : ℝ) (k m : ℕ) (q : ℝ)
    (J : Set ℝ) (Y : ℕ → ℝ) (S : Bounds.Scale ℕ) :=
  ∃ R B, 0 < R ∧ ∀ᶠ i in atTop, ∃ p K v,
    Replacement o κ (exp κ) c (Y i) θ a b P (width a b (clock o κ (Y i))) δ (S.size B i)
      (S.size (-R) i) (S.size R i) (S.size (-1) i) m q J p K ∧
    Run P (clock o κ (Y i)) (data (clock o κ (Y i)) p) v ∧
    Close o κ θ (Y i) k v

theorem sequence (hk : Barrier.high k m (Amplify.total k L))
    (hL : 1 ≤ L) (hr : ∀ t ≥ o.a, o.shift ≤ clock o κ t → ∀ θ,
      Evolve.Reference o (Meridian.sheet o κ θ) k L κ t)
    (h : Chosen o κ (exp κ) m q Y σ S)
    (hz : ∀ᶠ i in atTop, Exposure.Strip o κ (Exposure.limit o (Y i)) (Y i))
    (hab : a < b) (hp : exp κ*P = 2*π) (hf : b-a ≤ P)
    (hθ : ∀ x ∈ Icc a b, sin (θ+exp κ*x) ≠ 0)
    (ho : IsOpen J) (hj : q ∈ J) (c : ℝ) (hδ : 0 < δ) (hd : δ < 1) :
    Returns o κ c θ a b P δ k m q J Y S := by
  obtain ⟨R,B,hR,hh⟩ := actual h hab hp hf hθ ho hj c hδ hd
  have hT := h.data.late
  have hg := hT.top.eventually (eventually_ge_atTop (max 1 o.shift))
  have hw := hT.top.eventually (floor_width hab)
  have hb := (S.absorb 2 B).and (hT.upper (B+1) one_pos)
  rw [h.index] at hg hw hb
  have hP := (sub_pos.mpr hab).trans_le hf
  refine ⟨R,B,hR,?_⟩
  filter_upwards [hz,hg,hw,hb,hh] with i hi ht hu he hp'
  obtain ⟨p,K,hrp⟩ := hp'
  have h₀ := max_le_iff.mp ht
  have he' := he.1.trans he.2
  rw [one_mul] at he'
  obtain ⟨v,hv,hu'⟩ := single hp hP (hr _ hi.active h₀.2 θ) hL hi hk h₀.1
    (S.pos B i).le he' hu (upper hab _) hf hrp
  exact ⟨p,K,v,hrp,hv,hu'⟩

theorem return_strip (h : Generic.Survey o C) (hp : exp κ*P = 2*π) (k : ℕ) :
    ∃ m, 4 ≤ m ∧ Even m ∧ k+2 < m ∧ ∀ q, 1 < q → ∃ Y σ S,
      Chosen o κ (exp κ) m q Y σ S ∧ Tendsto Y atTop atTop ∧
      ∀ (a b θ : ℝ), a < b → b-a ≤ P → (∀ x ∈ Icc a b, sin (θ+exp κ*x) ≠ 0) →
      ∀ J, IsOpen J → q ∈ J → ∀ c δ, 0 < δ → δ < 1 →
        Returns o κ c θ a b P δ k m q J Y S := by
  obtain ⟨L,hL,hr⟩ := Meridian.reference (Exposure.regular h) κ k
  obtain ⟨m,hm,he,hk⟩ := Barrier.choose k (Amplify.total k L)
  refine ⟨m,hm,he,hk.1,fun q hq => ?_⟩
  obtain ⟨Y,σ,S,hc,hy,hz⟩ := Exposure.choose h hm he hq (exp_ne_zero κ) κ
  exact ⟨Y,σ,S,hc,hy,fun _ _ _ hab hf hθ _ ho hj c _ hδ hd =>
    sequence hk hL hr hc hz hab hp hf hθ ho hj c hδ hd⟩

end
end Tidal.Moor
