import Tidal.Tiling.Replacement

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tiling
noncomputable section
open scoped NNReal

open Collar Real
variable {a b w P x y δ A r : ℝ} {N : ℕ}
open Landing Takeoff Realize LocalWave
variable {κ ν c t q θ B C ε : ℝ} {o : Turn.Orbit} {m k : ℕ}
  {J : Set ℝ} {p : Piece} {W : Fin N → Wave} {f : Fin N → Piece}
open Bounds
variable {Y σ : ℕ → ℝ} {s : Scale ℕ}

/-- A family of periodic replacements of one closed arc, with an
explicit common small bound and exactly measured deleted length. -/
def Replacements (o : Turn.Orbit) (κ ν c θ a b P δ : ℝ) (m : ℕ) (q : ℝ)
    (J : Set ℝ) (Y : ℕ → ℝ) (s : Scale ℕ) :=
  ∃ R B, 0 < R ∧ ∀ᶠ i in atTop, ∃ p K,
    Replacement o κ ν c (Y i) θ a b P (width a b (Landing.clock o κ (Y i))) δ (s.size B i)
      (s.size (-R) i) (s.size R i) (s.size (-1) i) m q J p K

theorem actual (h : Chosen o κ ν m q Y σ s) (hab : a < b)
    (hp : ν*P = 2*π) (hf : b-a ≤ P) (hθ : ∀ x ∈ Icc a b, sin (θ+ν*x) ≠ 0)
    (ho : IsOpen J) (hj : q ∈ J) (c : ℝ) (hδ : 0 < δ) (hd : δ < 1) :
    Replacements o κ ν c θ a b P δ m q J Y s := by
  let T i := Landing.clock o κ (Y i)
  let D i := width a b (T i)
  let L := (fun x => θ+ν*x) '' Icc a b
  have hl : IsCompact L := isCompact_Icc.image (by fun_prop)
  have hu : ∀ z ∈ L, sin z ≠ 0 := by rintro _ ⟨x,hx,rfl⟩; exact hθ _ hx
  have hn := h.data.late.top.eventually (floor_width hab)
  rw [h.index] at hn
  obtain ⟨R,B,hR,hp'⟩ := place (D := D) h hl hu ho hj c hδ
    (fun _ => (mesh hab _).width) hn (per_width h (.of_forall fun _ => upper hab _))
  have hm := safe h.data.late R hab (sub_pos.mpr hd)
  rw [h.index] at hm
  refine ⟨R,B,hR,?_⟩
  filter_upwards [hp',hm,h.actual] with i hi ht he
  exact construct (mesh hab _) hp hf he.1 (s.pos _ _).le hδ (s.pos _ _).le ht
    (fun x hx => hi _ ⟨x,hx,rfl⟩)

theorem prescribe (hs : Generic.Survey o C) (hm : 4 ≤ m) (he : Even m) (hq : 1 < q)
    (hp : ν*P = 2*π) (κ : ℝ) :
    ∃ Y σ s, Chosen o κ ν m q Y σ s ∧
      ∀ (a b θ : ℝ), a < b → b-a ≤ P → (∀ x ∈ Icc a b, sin (θ+ν*x) ≠ 0) →
      ∀ J, IsOpen J → q ∈ J → ∀ c δ, 0 < δ → δ < 1 →
        Replacements o κ ν c θ a b P δ m q J Y s := by
  have hv : ν ≠ 0 := left_ne_zero_of_mul (by rw [hp]; exact two_pi_pos.ne' : ν*P ≠ 0)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := Landing.choose hs hm he hq hv κ
  exact ⟨_,_,_,h,fun _ _ _ hab hf hθ _ ho hj c _ hδ hd => actual h hab hp hf hθ ho hj c hδ hd⟩

end
end Tidal.Tiling
