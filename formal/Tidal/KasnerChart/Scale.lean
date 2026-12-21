import Tidal.KasnerChart.Whole

open Set Filter Topology Metric MeasureTheory
namespace Tidal.KasnerChart
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Homogeneous
open scoped ContDiff Classical
variable {s : Model} {t x y u α β : ℝ}
  {h : Branch s.P s.g} {r : Roots s.g α β}

def first (s : Model) (t : ℝ) := s.U (t,0)^2
def scale (s : Model) (a b t : ℝ) := s.V (t,0)^2*((a-density s.g t)/(a-b))
def power (s : Model) (q t : ℝ) : ℝ := (remain s t/remain s s.A)^(2*q)

theorem weight (h : Branch s.P s.g) (d : ℝ) {f : ℝ → ℝ} (hp : ∀ t, 0 < f t)
    (hd : ∀ t, HasDerivAt f (-d/density s.g t*f t) t) (t : ℝ) :
    f t = f s.A * power s (d/total s) t := by
  have he : ∀ t, HasDerivAt
      (fun y => log (f y)-log (remain s y)*(2*(d/total s))) 0 t := by
    intro y
    have hn := positive s.g y
    have ht := total_pos h
    apply (((hd y).log (hp y).ne').sub ((log_rate h y).mul_const _)).congr_deriv
    rw [mul_div_cancel_right₀ _ (hp y).ne']
    field_simp
    ring
  have hh := conserved he t s.A
  have hx := div_pos (remain_pos h t) (remain_pos h s.A)
  rw [power,← Real.log_injOn_pos.eq_iff (hp t) (mul_pos (hp s.A) (Real.rpow_pos_of_pos hx _)),
    log_mul (hp _).ne' (rpow_pos_of_pos hx _).ne',log_rpow hx,log_div (remain_pos h t).ne'
      (remain_pos h _).ne']
  linarith

theorem first_time (s : Model) (t : ℝ) :
    HasDerivAt (first s) (velocity s.g t*first s t) t := by
  apply (((line (s.solution.height (t,0))).div_const 2).exp.pow 2).congr_deriv
  simp only [first,Model.U,velocity, Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
  ring

theorem second_time (s : Model) (t : ℝ) :
    HasDerivAt (fun u => s.V (u,0)^2) ((-2-velocity s.g t)*s.V (t,0)^2) t := by
  apply ((((hasDerivAt_id' t).neg.sub
    ((line (s.solution.height (t,0))).div_const 2)).exp).pow 2).congr_deriv
  simp only [Model.V,velocity,Pi.sub_apply,Pi.neg_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 from rfl,pow_one]
  ring

theorem slope (r : Roots s.g α β) (t : ℝ) :
    φ s.g t = 4*(α-density s.g t)*(density s.g t-β) := by
  have hc := constraint s.g t
  rw [← r.sum,← r.prod] at hc
  linarith

theorem change (h : Branch s.P s.g) {a b : ℝ}
    (hf : ∀ t, φ s.g t = 4*(a-density s.g t)*(density s.g t-b)) (t : ℝ) :
    HasDerivAt (scale s a b) (-(momentum s.g 0+2*b)/density s.g t*scale s a b t) t := by
  have hn := positive s.g t
  have hh := hf t
  unfold φ at hh
  have he : density s.g t*strength s.g t = 2*(a-density s.g t)*(density s.g t-b)/density s.g t := by
    rw [eq_div_iff hn.ne']; linarith
  apply ((second_time s t).mul (((h.dn t).const_sub a).div_const (a-b))).congr_deriv
  rw [h.p_eq 0 t,scale,momentum,neg_mul,neg_neg,he]
  ring_nf
  field_simp
  ring

theorem weights (h : Branch s.P s.g) (r : Roots s.g α β) (t : ℝ) :
    let q := parameter s.g β
    first s t = first s s.A*power s (Taub.lo q) t ∧
      scale s α β t = scale s α β s.A*power s (Taub.mid q) t ∧
      scale s β α t = scale s β α s.A*power s (Taub.hi q) t := by
  have hp : ∀ u, 0 < first s u := fun u => pow_pos (s.Upos _) _
  have hm : ∀ u, 0 < scale s α β u := fun u =>
    mul_pos (pow_pos (s.Vpos _) _) (div_pos (sub_pos.mpr (r.between u).2) (sub_pos.mpr r.ordered))
  have hh : ∀ u, 0 < scale s β α u := fun u =>
    mul_pos (pow_pos (s.Vpos _) _) (div_pos_of_neg_of_neg
      (sub_neg.mpr (r.between u).1) (sub_neg.mpr r.ordered))
  obtain ⟨h₀,h₁,h₂⟩ := h.kasner r 0
  dsimp only
  rw [← h₀,← h₁,← h₂]
  refine ⟨weight h _ hp ?_ t,weight h _ hm (change h (slope r)) t,
    weight h _ hh (change h ?_) t⟩
  · intro u
    have hn := positive s.g u
    rw [neg_neg,h.p_eq 0 u,momentum,mul_div_cancel_left₀ _ hn.ne']
    exact first_time s u
  intro u
  rw [slope r]
  ring

end
end Tidal.KasnerChart
