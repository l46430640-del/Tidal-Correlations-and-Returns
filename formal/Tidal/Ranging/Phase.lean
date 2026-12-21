import Tidal.Ranging.Point
import Tidal.Sharp.Resolution

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

namespace Point
open Sharp
variable {p : Point C δ} {w : ℕ → Point C δ} {σ : ℕ → ℂ}

theorem raw (C δ : ℝ) :
    ∃ K > 0, ∃ A, ∀ p : Point C δ, A ≤ p.date →
      |p.q-p.shape| ≤ exp (K*log p.date-2*p.date) := by
  apply uniform (T := date) (R := fun p d => |p.q-p.shape| ≤ exp (d-2*p.date))
  · exact fun _ _ _ h ha => ha.trans (exp_le_exp.mpr (sub_le_sub_right h _))
  intro w ht s hs
  have e := epoch ht hs
  obtain ⟨_,m⟩ := e.base
  let t i := (w i).a.z (w i).j
  filter_upwards [(reciprocal e m t).estimate,s.top.eventually (eventually_ge_atTop 0)]
    with i hi hh
  refine hi.trans (exp_le_exp.mpr ?_)
  change -(2*(min (w i).date (w i).date-|(w i).a.o.s ((w i).a.z (w i).j)|-
    s.height i)) ≤ 10*s.height i-2*(w i).date
  rw [min_self,((w i).a.chain _).left,abs_zero]
  linarith only [hh]

def Resolution (p : Point C δ) (r d : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → (m:ℝ)*n ≤ exp (2*p.floor-d*log p.date) →
    SameSide r p.shape (m/n) ∧ SameSide p.q p.shape (m/n)

theorem exact_side (hk : 0 < K) (p : Point C δ) (ht : 1 ≤ p.date)
    (h : ∀ (a : Train) (j m n : ℕ) (B : ℝ), Controlled a C → a.T j = p.date →
      0 < m → 0 < n → B ≤ 2*p.date → (m:ℝ)*n ≤ exp (B-4*log p.date) →
      exp (-B) < |Shadow.q a.r j-m/(n:ℝ)|)
    (hl : |p.q-p.shape| ≤ exp (K*log p.date-2*p.floor))
    (hr : |x-p.shape| ≤ exp (K*log p.date-2*p.floor)) : Resolution p x (K+4) := by
  intro m n hm hn he
  rw [show 2*p.floor-(K+4)*log p.date = 2*p.floor-K*log p.date-4*log p.date by ring] at he
  have hs := h _ _ _ _ _ p.good rfl hm hn (by
    have hx : p.floor ≤ p.date := min_le_left ..
    linarith only [hx,mul_nonneg hk.le (log_nonneg ht)]) he
  rw [neg_sub] at hs
  exact ⟨sides (hr.trans_lt hs),sides (hl.trans_lt hs)⟩

end Point

end
end Tidal.Ranging
