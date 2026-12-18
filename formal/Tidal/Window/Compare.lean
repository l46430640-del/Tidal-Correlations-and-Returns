import Tidal.Window.Geometry

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical

namespace Span

def Running (D y : ℝ → ℝ) (k t : ℝ) : Prop :=
  0 < D t ∧ 0 < y t ∧ y t < k ∧
    ∃ d > 0, ∃ v, HasDerivAt D (-d) t ∧ HasDerivAt y v t ∧
      Bounds (arcRate k (y t) v*(D t/d))

def logOdds (y : ℝ → ℝ) (k t : ℝ) := log (k+y t)-log (k-y t)

variable {D y : ℝ → ℝ} {k t p e : ℝ}

/-- No differentiation of eigenvectors or of asymptotic equivalents. -/
theorem Running.deriv (h : Running D y k t) :
    ∃ a c, HasDerivAt (logOdds y k) a t ∧ HasDerivAt (fun w => log (D w)) c t ∧
      0 ≤ 13*a+20*c ∧ 10*a+49*c ≤ 0 := by
  obtain ⟨hp,hy,hk,d,hd,v,hD,hY,hl,hr⟩ := h
  have hz := ((hY.const_add k).log (add_pos (hy.trans hk) hy).ne').sub
    ((hY.const_sub k).log (sub_pos.mpr hk).ne')
  rw [neg_div,sub_neg_eq_add] at hz
  refine ⟨_,_,hz,hD.log hp.ne',?_,?_⟩
  · rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hd] at hl
    rw [← mul_le_mul_iff_left₀ hp,add_mul,mul_assoc 20,div_mul_cancel₀ _ hp.ne']
    unfold arcRate at hl
    linarith only [hl]
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hd] at hr
  unfold arcRate at hr
  rw [← mul_le_mul_iff_left₀ hp,add_mul,mul_assoc 49,div_mul_cancel₀ _ hp.ne']
  linarith only [hr]

theorem Running.log (h : Running D y k t) : log (odds k (y t)) = logOdds y k t :=
  log_div (add_pos (h.2.1.trans h.2.2.1) h.2.1).ne' (sub_pos.mpr h.2.2.1).ne'

theorem integrate (ht : p ≤ e) (hs : ∀ t ∈ Icc p e, Running D y k t) :
    let A := odds k (y e)/odds k (y p)
    let B := D p/D e
    0 < A ∧ 0 < B ∧ 20*log B ≤ 13*log A ∧ 10*log A ≤ 49*log B := by
  have hp := hs p (left_mem_Icc.mpr ht)
  have he := hs e (right_mem_Icc.mpr ht)
  have ha := odds_pos hp.2.1 hp.2.2.1
  have hb := odds_pos he.2.1 he.2.2.1
  refine ⟨div_pos hb ha,div_pos hp.1 he.1,?_⟩
  rw [log_div hp.1.ne' he.1.ne',log_div hb.ne' ha.ne',he.log,hp.log]
  constructor
  · have hd := decreases (f := fun w => -(13*logOdds y k w+20*log (D w))) ht (by
      intro t h
      obtain ⟨a,c,hu,hv,hl,_⟩ := (hs t h).deriv
      exact ⟨_,((hu.const_mul 13).add (hv.const_mul 20)).neg,neg_nonpos.mpr hl⟩)
    linarith only [hd]
  have hd := decreases (f := fun w => 10*logOdds y k w+49*log (D w)) ht (by
    intro t h
    obtain ⟨a,c,hu,hv,_,hr⟩ := (hs t h).deriv
    exact ⟨_,(hu.const_mul 10).add (hv.const_mul 49),hr⟩)
  linarith only [hd]

/-- Slack allows the endpoint odds to be read from the measured shape. -/
theorem powers {A B R : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hl : 20*log B ≤ 13*log A) (hr : 10*log A ≤ 49*log B)
    (hp : 0 < R) (hu : R^49 < A^50) (hv : A^39 < R^40) :
    R < B^5 ∧ B^3 < R^2 := by
  replace hu := log_lt_log (by positivity) hu
  replace hv := log_lt_log (by positivity) hv
  rw [← log_lt_log_iff hp (by positivity),← log_lt_log_iff (pow_pos hb 3) (pow_pos hp 2)]
  simp only [log_pow,Nat.cast_ofNat] at hu hv ⊢
  constructor <;> linarith only [hu,hv,hl,hr]

section
variable {s : Scale ℕ} {f g : ℕ → ℝ} {k y q : s.K}

theorem read_ratio (hf : Read s f q) (hl : 1 < q) (hr : q < 2) :
    Read s (fun i => sweepRatio (f i)) (sweepRatio q) :=
  (((Read.two s).add hf).mul (((Read.two s).mul hf).sub (Read.one s))).div
    (((Read.two s).sub hf).mul (((Read.two s).mul hf).add (Read.one s)))
    (mul_pos (sub_pos.mpr hr) (add_pos (mul_pos two_pos (zero_lt_one.trans hl)) one_pos)).ne'

theorem read_odds (hf : Read s f k) (hg : Read s g y) (h : y < k) :
    Read s (fun i => odds (f i) (g i)) (odds k y) :=
  (hf.add hg).div (hf.sub hg) (sub_pos.mpr h).ne'

theorem compare {D Y : ℕ → ℝ → ℝ} {p e : ℕ → ℝ} {X : Core s.K}
    (hm : X.Valid) (he : X.q < 2)
    (hk : Read s g X.k) (hq : Read s f X.q)
    (hl : Read s (fun i => Y i (p i)) X.first) (hr : Read s (fun i => Y i (e i)) X.last)
    (ht : ∀ i, p i ≤ e i)
    (hs : ∀ᶠ i in s.u, ∀ t ∈ Icc (p i) (e i), Running (D i) (Y i) (g i) t) :
    ∀ᶠ i in s.u, let B := D i (p i)/D i (e i)
                 sweepRatio (f i) < B^5 ∧ B^3 < sweepRatio (f i)^2 := by
  have h := hm.sweep.toShape
  have h₀ := read_odds hk hl h.centers.2.1
  have h₁ := read_odds hk hr (h.end_era he)
  have hh := h₁.div h₀ (odds_pos h.centers.1 h.centers.2.1).ne'
  unfold Core.first Core.last at hh
  rw [factor h] at hh
  have ha := read_ratio hq h.ordered he
  have hb := ratio_gt h.ordered he
  filter_upwards [hs,ha.positive (zero_lt_one.trans hb),
    (ha.pow 49).lt (hh.pow 50) (pow_lt_pow_right₀ hb (by decide)),
    (hh.pow 39).lt (ha.pow 40) (pow_lt_pow_right₀ hb (by decide))] with i hi hR hu hv
  obtain ⟨hA,hB,hL,hU⟩ := integrate (ht i) hi
  exact powers hA hB hL hU hR hu hv

end
end Span

end
end Tidal.Letter
