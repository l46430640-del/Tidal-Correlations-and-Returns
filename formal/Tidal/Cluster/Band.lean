import Tidal.Cluster.Small
import Tidal.Cluster.Shade
import Tidal.Cluster.Partners
import Tidal.Scale.Width
import Tidal.Scale.Secant

open Set Filter Topology Real MeasureTheory
namespace Tidal.Cluster
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical

variable {v : ℕ → Bool} {σ δ x y : ℝ} {s n : ℕ} {C : Set ℝ}

/-- Both phases stay near the same end of the cylinder. -/
theorem Band.bounds (h : Band v s δ C) (hs : Streak.Sign σ)
    (hd : Streak.side σ n = 1) (hx : Point x)
    (hv : 400000000 ≤ digit x n) (hy : y ∈ fan x n C) :
    σ*(y-x) ∈ Icc (mesh x n/200000000) (mesh x n/10000) := by
  obtain ⟨hp,ha,hc⟩ := hy
  have h₁ := (bound hx n).1
  have h₂ := mul_le_mul_of_nonneg_right (show (400000000:ℝ) ≤ digit x n by exact_mod_cast hv)
    (hx.iter n).1.1.le
  have hg : 3/400000000 < Streak.side σ n*(gaussMap^[n] y-gaussMap^[n] x) := by
    rw [hd]
    linarith only [h₁,h₂,(h.sub hc).1]
  have hh : 3/400000000 < |gaussMap^[n] x-gaussMap^[n] y| := by
    rw [hd] at hg
    linarith only [hg,neg_le_abs (gaussMap^[n] x-gaussMap^[n] y)]
  have he : σ*(y-x) = |x-y| := by
    have hb : 0 ≤ σ*(y-x) := by
      by_contra! hu
      have hr := Streak.monotone hp hx ha.symm hs (by linarith only [hu])
      linarith only [hg,hr]
    rw [← abs_of_nonneg hb,abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,
      one_mul,abs_sub_comm]
  rw [he]
  have hu : branch x n (gaussMap^[n] x) = x := hx.prefix n
  have hv : branch x n (gaussMap^[n] y) = y := by
    change gaussWord (word x n).val _ = _
    rw [same_word.mp ha]
    exact hp.prefix n
  have hl := short_distance x n ⟨(hx.iter n).1.1,by linarith only [h₁,h₂]⟩
    ⟨(hp.iter n).1.1,(h.sub hc).2⟩
  rw [hu,hv] at hl
  refine ⟨by linarith only [hl,positive x n,mul_lt_mul_of_pos_left hh (positive x n)],?_⟩
  have hj : |gaussMap^[n] x-gaussMap^[n] y| ≤ 1/10000 := by
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,(hx.iter n).1.1,(h.sub hc).1,(h.sub hc).2]
  rw [mesh,div_div,le_div_iff₀ (by have := Q_pos x n; positivity)]
  linarith only [hj,(gain hx hp ha).1]

theorem Band.fan (h : Band v s δ C) (x : ℝ) (n : ℕ) :
    ENNReal.ofReal (999/10000000*Spelling.mass v s*mesh x n) ≤ volume (Cluster.fan x n C) := by
  have hu := positive x n
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (short_fan x n
    (h.sub.trans (Ioo_subset_Ioo (by norm_num) le_rfl)))
  linarith only [mul_le_mul_of_nonneg_right h.size hu.le,mul_pos (Spelling.positive v s) hu]

private theorem close_to_base (h : Band v s δ C) (hs : Streak.Sign σ)
    (hσ : Streak.side σ n = 1) (hx : Point x)
    (hv : 400000000 ≤ digit x n) (hy : y ∈ fan x n C) : |y-x| ≤ 1/10000 := by
  have he := h.bounds hs hσ hx hv hy
  have hg : mesh x n ≤ 1 := by
    rw [mesh,div_le_iff₀ (sq_pos_of_pos (Q_pos ..)),one_mul]
    exact one_le_pow₀ (Q_lower ..)
  have ht : σ*(y-x) = |y-x| := by
    rw [← abs_of_nonneg ((by have := positive x n; positivity : 0 ≤ mesh x n/200000000).trans he.1),
      abs_mul,show |σ| = 1 by rcases hs with rfl|rfl <;> norm_num,one_mul]
  rw [← ht]
  linarith only [hg,he.2]

def span (x : ℝ) (n : ℕ) := mesh x n/(9998*(3+x))

theorem span_bounds (hx : Point x) (n : ℕ) : 0 < span x n ∧ span x n ≤ mesh x n/29000 := by
  have hp := positive x n
  have ht := hx.1.1
  unfold span
  exact ⟨by positivity,div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)⟩

section
variable {A T l V ε : ℝ} {a q : ℕ} {D : Fin (q+1) → Set ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem Band.partners (h : Band v s δ C) (hσ : Streak.side σ n = 1)
    (hv : Scale.Supply V σ l E (D 0) f) (he : Scale.error V ≤ 1/100000)
    (hd : 0 < dust (Spelling.mass v s)) (hr : Ready δ (f l) A T a) (ha : a ≤ n)
    (hn : mesh (f l) a ≤ T*mesh (f l) n)
    (hm : ∀ j, Abundant (D j) q (dust (Spelling.mass v s)) (2*mesh (f l) n))
    (hg : 400000000 ≤ digit (f l) n) :
    ENNReal.ofReal (249/250*Spelling.mass v s*span (f l) n) ≤
      volume (Cluster.partners A T C l a n f D) := by
  have hu := positive (f l) n
  have hp := Spelling.positive v s
  have ht := hv.point.1.1
  have ht' := (span_bounds hv.point n).1
  refine shared_size hv hd hu hm ?_ (h.fan _ _) ((hr.loss ha hn C).trans
    (ENNReal.ofReal_le_ofReal (by gcongr; exact h.le))) (by positivity)
    (by positivity : (0:ℝ) ≤ 10001/10000*(3+f l)) ?_ ?_
  · intro y hy
    have ht := h.bounds hv.chart.1 hσ hv.point hg hy
    exact ⟨lt_of_lt_of_le (by positivity) ht.1,by linarith only [ht.2,hu]⟩
  · have heq : 10001/10000*(3+f l)*(249/250*Spelling.mass v s*span (f l) n) =
        (10001/10000*(249/250)/9998)*Spelling.mass v s*mesh (f l) n := by
      unfold span
      field_simp
    rw [heq]
    unfold dust
    linarith only [mul_pos hp hu]
  intro x hx h₁ y hy h₂
  have ha {z} := close_to_base (y := z) h hv.chart.1 hσ hv.point hg
  exact (hv.chart.nearby he hx hy ht (ha h₁) (ha h₂)).2

theorem Band.amplitude (h : Band v s δ C) (hσ : Streak.side σ n = 1)
    (hv : Scale.Supply V σ l E (D 0) f) (hs : Scale.error V ≤ 1/100000)
    (hg : 400000000 ≤ digit (f l) n) (he : ε ∈ Cluster.partners A T C l a n f D) :
    ε ∈ Icc (mesh (f l) n/1000000000) (span (f l) n) := by
  have ht := h.bounds hv.chart.1 hσ hv.point hg he.2.2.1
  have hb := hv.chart.gap (hs.trans (by norm_num)) hv.base (hv.allowed _ (he.2.1 0))
  rw [add_sub_cancel_left,abs_of_pos he.1.1,abs_sub_comm] at hb
  have hp := positive (f l) n
  have hh : σ*(f (l+ε)-f l) = |f (l+ε)-f l| := by
    rw [← abs_of_nonneg ((by positivity : 0 ≤ mesh (f l) n/200000000).trans ht.1),abs_mul,
      show |σ| = 1 by rcases hv.chart.1 with h|h <;> rw [h] <;> norm_num,one_mul]
  rw [hh] at ht
  refine ⟨by linarith [ht.1,hb.2],?_⟩
  have hl := hv.point.1.1
  have he' := (hv.chart.nearby hs (hv.allowed _ (he.2.1 0)) hv.base hl
    (close_to_base h hv.chart.1 hσ hv.point hg he.2.2.1) (by simp)).1
  rw [add_sub_cancel_left,abs_of_pos he.1.1] at he'
  rw [span,le_div_iff₀ (by positivity)]
  linarith only [he',ht.2,hp]

end

end
end Tidal.Cluster
