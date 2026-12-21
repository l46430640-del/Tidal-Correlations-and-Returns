import Tidal.Moor.State

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Moor
noncomputable section
open scoped NNReal

open Real Weighted Collar Amplify AreaWave Evolve
open scoped ContDiff ENat
variable {a b x y z t s P A κ θ B C w h δ ν c r ε q : ℝ} {o : Turn.Orbit}
  {k m : ℕ} {p d : Piece} {f g : Row} {v u : Sheet} {K J : Set ℝ}

theorem smooth (hp : ∀ x, p.Valid x) (A : ℝ) : ContDiff ℝ ∞ (data A p) := by
  apply contDiff_pi.mpr; intro i
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hn := (hp x).positive.ne'
  have hf := (hp x).smooth
  have hd := (hp x).twist
  have hx : ContDiffAt ℝ ∞ (deriv (p.p .f)) x := (hf .f).derivWithin (by simp)
  fin_cases i <;> simp [data,pack,Piece.U] <;> fun_prop (disch := exact hn)

theorem conserved (hp : ∀ x, p.Valid x) (A : ℝ) : balance (data A p) := by
  intro x
  have hn := (hp x).positive
  have ht := (hp x).twist.differentiableAt (by simp)
  have hd : deriv (col (data A p) 1) x = 2*deriv p.d x :=
    ((ht.hasDerivAt.const_mul 2).sub_const (log 2)).deriv
  obtain ⟨hw,hy,hm,hz⟩ := entries p A x
  rw [hd,current,hw,hy,hm,hz]
  simp only [data,pack,Matrix.cons_val_zero,Piece.U]
  rw [exp_sub,exp_log hn,neg_add,exp_add,exp_neg (p.p .f x)]
  have he := (hp x).zero
  unfold Piece.constraint at he
  have := exp_pos (p.p .f x)
  field_simp
  linear_combination exp (-A)*he

theorem data_ready (hp : ∀ x, p.Valid x) (hl : p.move P = p) (hP : 0 < P)
    (ha : ∃ x, 0 < energy (data A p) x) : Ready P (data A p) :=
  ⟨hP,smooth hp A,repeats hl A,conserved hp A,ha⟩

theorem diff (hc : Cost A h B k p d x) (hh : 0 < h) (hw : |w| ≤ h) :
    Delta w k x (2*B*h^(k+1)) (data A p) (data A d) := by
  have ha := (hc (.inl .l)).resize hh hw
  have hb := (hc (.inl .d)).resize hh hw
  have he (i : Fin 4) : Control w k x (p.U A i-d.U A i) (B*h^(k+1)) :=
    (hc (.inr (some i))).resize hh hw
  intro i
  rw [mul_assoc,two_mul]
  fin_cases i
  · have hl : Control w k x (signal d A (.inl .l)-signal p A (.inl .l)) (B*h^(k+1)) := by
      have ht := ha.scale (-1)
      simpa [order] using! ht
    apply (hl.mono (le_add_of_nonneg_left hl.nonneg)).cong
    filter_upwards with y; simp [col,data,pack,signal,Piece.values]
  · have ht : Control w k x (p.d-d.d) (B*h^(k+1)) := hb
    apply (ht.add ht).cong
    filter_upwards with y; simp [col,data,pack]; ring
  · apply ((he 0).add (he 2)).cong
    filter_upwards with y; simp [col,data,pack]; ring
  · apply ((he 0).sub (he 2)).cong
    filter_upwards with y; simp [col,data,pack]; ring
  · apply ((he 1).add (he 3)).cong
    filter_upwards with y; simp [col,data,pack]; ring
  · apply ((he 1).sub (he 3)).cong
    filter_upwards with y; simp [col,data,pack]; ring

end
end Tidal.Moor
