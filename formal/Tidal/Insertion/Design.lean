import Tidal.Insertion.Near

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

theorem fee (hε : 0 < ε) {C : ℝ} (hC : 0 ≤ C) :
    ∃ d > (0 : ℝ), d ≤ ε/2 ∧ ENNReal.ofReal d * ENNReal.ofReal C ≤ ENNReal.ofReal (ε/2) := by
  obtain ⟨d,hd,h⟩ := exists_between (show 0 < ε/2/(1+C) by positivity)
  rw [lt_div_iff₀ (by positivity),mul_add,mul_one] at h
  refine ⟨d,hd,by linarith [mul_nonneg hd.le hC],?_⟩
  rw [← ENNReal.ofReal_mul hd.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem margin_bound (P : ℝ) (hd : 0 ≤ d) :
    volume (Ico (0 : ℝ) P \ Ioo d (P-d)) ≤ ENNReal.ofReal (2*d) := by
  have hh : Ico (0 : ℝ) P \ Ioo d (P-d) ⊆ Icc 0 d ∪ Icc (P-d) P := by
    intro x hx
    rcases le_or_gt x d with hs|hs
    · exact .inl ⟨hx.1.1,hs⟩
    exact .inr ⟨not_lt.mp fun ht => hx.2 ⟨hs,ht⟩,hx.1.2.le⟩
  apply le_trans (measure_mono hh) ((measure_union_le _ _).trans _)
  rw [Real.volume_Icc,Real.volume_Icc,sub_sub_cancel,sub_zero,← ENNReal.ofReal_add hd hd,two_mul]

theorem design (hp : 0 < P) (hf : Profile f) (hε : 0 < ε) (hB : P ≤ B) :
    ∃ (d : ℝ), 0 < d ∧ ∃ (N : ℕ) (r : ℝ) (K : Set ℝ) (l h : Fin N → ℝ)
      (Z : Fin N → Option (Set ℝ)), Design P r ε (Ioo d (P-d)) K f l h Z ∧
        volume (Ico 0 P \ K) ≤ ENNReal.ofReal (ε/2) ∧
        volume (Ico 0 P \ K) * ENNReal.ofReal (2*B) ≤ ENNReal.ofReal (ε/2) := by
  obtain ⟨p,hp',hu,hv⟩ := fee hε (mul_nonneg two_pos.le (hp.le.trans hB))
  let d := p/4
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < ENNReal.ofReal (2*d) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨N,r,K,l,h,Z,hs,hh⟩ := arrange hp hf (isOpen_Ioo (a := d) (b := P-d)) hε he.ne'
  have hx : volume (Ico 0 P \ K) ≤ ENNReal.ofReal p := by
    apply le_trans _ ((measure_union_le _ _).trans (add_le_add (margin_bound P hd.le) hh) |>.trans
      (show ENNReal.ofReal (2*d) + ENNReal.ofReal (2*d) ≤ ENNReal.ofReal p by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by unfold d; linarith)))
    apply measure_mono
    intro x hx
    by_cases h : x ∈ Ioo d (P-d)
    · exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
    exact Or.inl ⟨hx.1,h⟩
  exact ⟨d,hd,N,r,K,l,h,Z,hs,hx.trans (ENNReal.ofReal_le_ofReal hu),
    (mul_le_mul_of_nonneg_right hx (by positivity)).trans hv⟩

end
end Tidal.Insertion
