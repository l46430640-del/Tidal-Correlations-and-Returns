import Tidal.Universal.Override
import Tidal.Universal.Windows
import Tidal.Universal.Programme

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Universal
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Pilot FreeFall
open scoped ContDiff ENat ENNReal Classical
variable {s r : Model} {μ q : Plane} {p : Point} {h : Form} {B t x E d a b c D κ θ P C : ℝ}
  {γ : ℝ → Plane} {α : ℝ → ℝ} {G W : World} {o : Turn.Orbit}
  {S J : Set ℝ} {m : Charge} {f : ℝ → ℝ}
open Arrivals

variable {ε L : ℝ} {k : ℕ} {V : Plane → Prop} {S₀ : Set ℝ}

variable {Y X Z : ℕ → World} {U I : ℕ → Set ℝ} {F : ℕ → ℝ → ℝ}
  {hX : ∀ n, Solution s.P (X n)} {hY : ∀ n, Solution s.P (Y n)}
  {δ M : ℕ → ℝ}

variable {f₀ : ℝ → ℝ} {K : Set ℝ} {ρ : ℝ} {n : ℕ}

variable {w : ℕ → ℝ}

/-- Simultaneous recurrence of each rational word, on one residual set. -/
theorem blocks {A : ℕ → ℝ → ℝ → Prop} (hc : Icc 0 P ⊆ closure J)
    (hw : ∀ p : Mesh, ∃ᶠ n in atTop, ∀ i : Fin p.1, w (n+i) = digit (p.2 i))
    (ha : ∀ x ∈ J, ∀ᶠ j in atTop, ∀ᶠ y in 𝓝 x, A j (w j) y) :
    ∀ᶠ x in residual ℝ, ∀ p : Mesh, x ∈ Icc 0 P →
      ∃ᶠ n in atTop, ∀ i : Fin p.1, A (n+i) (digit (p.2 i)) x := by
  refine eventually_countable_forall.mpr fun p => ?_
  filter_upwards [windows (A := fun j => A j (w j)) hc ha (hw p) (fun n => n+p.1)] with x hx he
  refine (hx he).mono fun n hn i => ?_
  rw [← hn.1 i]
  exact hn.2 _ ⟨Nat.le_add_right ..,Nat.add_le_add_left i.isLt.le _⟩

theorem approximate_digit (hε : 0 < ε) (ht : t = 0 ∨ 1 ≤ t) :
    ∃ q : ℚ, ∀ {s W U x d}, d ≤ ε/2 → Sees s W U d (digit q) x → Sees s W U ε t x := by
  rcases ht with rfl|ht
  · refine ⟨0,?_⟩
    intro s W U x d hd hh
    rw [show digit 0 = 0 by norm_num [digit]] at hh
    exact .inl (hh.resolve_right fun he => by linarith only [he.1])
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < t+ε/2 by linarith)
  refine ⟨q,?_⟩
  intro s W U x d hd hh
  rw [digit,if_pos (ht.trans hq.le)] at hh
  obtain ⟨_,hx,hv⟩ := hh.resolve_left fun he => by linarith only [he.1,ht,hq]
  refine .inr ⟨ht,hx,?_⟩
  rw [abs_lt] at hv ⊢
  constructor <;> linarith only [hd,hv,hq',hq,hε]

def Rich (s : Model) {Y : ℕ → World} (hY : ∀ n, Solution s.P (Y n)) (Z : ℕ → World)
    (U : ℕ → Set ℝ) (x : ℝ) :=
  ∀ (m : ℕ) (v : Fin m → ℝ), (∀ i, v i = 0 ∨ 1 ≤ v i) →
    ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∀ i : Fin m,
      Sees (change s (hY (n+i))) (Z (n+i)) (U (n+i)) ε (v i) x

theorem rich (hc : Icc 0 s.P ⊆ closure J)
    (hw : ∀ p : Mesh, ∃ᶠ n in atTop, ∀ i : Fin p.1, w (n+i) = digit (p.2 i))
    (ha : ∀ x ∈ J, ∀ᶠ j in atTop, ∀ᶠ y in 𝓝 x,
      Sees (change s (hY j)) (Z j) (U j) (error δ j) (w j) y) :
    ∀ᶠ x in residual ℝ, x ∈ Icc 0 s.P → Rich s hY Z U x := by
  let A (j : ℕ) := Sees (change s (hY j)) (Z j) (U j) (error δ j)
  filter_upwards [blocks (A := A) hc hw ha] with x hx he m v hv ε hε
  let q (i : Fin m) := (approximate_digit hε (hv i)).choose
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Prescription.tol_zero.eventually (ge_mem_nhds (half_pos hε)))
  apply frequently_atTop.mpr
  intro b
  obtain ⟨n,hn,hh⟩ := frequently_atTop.mp (hx ⟨m,q⟩ he) (max b k)
  refine ⟨n,(max_le_iff.mp hn).1,fun i => ?_⟩
  have hd : error δ (n+i) ≤ ε/2 := (min_le_right ..).trans
    (hk _ ((max_le_iff.mp hn).2.trans (Nat.le_add_right ..)))
  exact (approximate_digit hε (hv i)).choose_spec hd (hh i)

end
end Tidal.Universal
