import Tidal.Transverse.Drift

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

/-! From two scalar drifts back to the measured return map. -/

structure Landing (A : Train) (i : ℕ) (M : ℝ) : Prop where
  speed : 1 ≤ M*A.v i
  energy : A.H i ≤ 1
  gap : 1 ≤ M*(1-A.r i)

structure Touch (A B : Train) (i : ℕ) (M δ : ℝ) : Prop where
  left : Landing A i M
  right : Landing B i M
  tiny : Tiny M δ
  H : Fit M δ 4 1 (A.H i) (B.H i)
  v : Fit M δ 4 1 (A.v i) (B.v i)

variable {A B : Train} {i : ℕ} {u t σ M δ C α : ℝ}

theorem Landing.Mpos (h : Landing A i M) : 0 < M :=
  pos_of_mul_pos_left (zero_lt_one.trans_le h.speed) (A.vpos i).le

theorem Landing.mass (h : Landing A i M) : 1 ≤ M^1*A.H i := by
  rw [pow_one]
  exact h.speed.trans (mul_le_mul_of_nonneg_left (A.vlt i).le h.Mpos.le)

theorem landing (ha : A.Late C α) (wa : AtScale A u) (ht : A.T i ≤ u^10) :
    Landing A i (cost u) := by
  refine ⟨by rw [mul_comm]; exact wa.speed_min ht,ha.h_le i,?_⟩
  rw [mul_comm]
  exact (ha.gap i).trans (mul_le_mul_of_nonneg_left (ht.trans (cost_pow wa.big (by decide)))
    (sub_nonneg.mpr (A.observed i).2.le))

theorem Match.touch (h : Match A B i u) (ha : A.Late C α) (hb : B.Late C α)
    (wa : AtScale A u) (wb : AtScale B u) (hd : Tiny (cost u) (delta A.o B.o)) :
    Touch A B i (cost u) (delta A.o B.o) := by
  have aux (D : Train) (hd : D.Late C α) : |D.H i| ≤ 1 ∧ |D.v i| ≤ 1 := by
    rw [abs_of_pos ((D.vpos i).trans (D.vlt i)),abs_of_pos (D.vpos i)]
    exact ⟨hd.h_le i,(D.vlt i).le.trans (hd.h_le i)⟩
  exact ⟨landing ha wa h.capA,landing hb wb h.capB,hd,
    Fit.unit hd.big hd.pos (aux A ha).1 (aux B hb).1 h.energy,
    Fit.unit hd.big hd.pos (aux A ha).2 (aux B hb).2 h.speed⟩

theorem shape_eq (A : Train) (i : ℕ) : shape (A.r i) = A.v i / A.H i := by
  rw [eq_div_iff ((A.vpos i).trans (A.vlt i)).ne',shape,div_mul_eq_mul_div,
    div_eq_iff (by positivity)]
  have hh : 2*A.H i*A.r i = A.v i*(1+A.r i^2) := (phase_eq (A.vpos i) (A.vlt i)).2.2
  linarith only [hh]

theorem Touch.r (h : Touch A B i M δ) : Fit M δ 13 1 (A.r i) (B.r i) := by
  have ha := A.observed i
  have hb := B.observed i
  refine Fit.unit h.tiny.big h.tiny.pos (by rw [abs_of_pos ha.1]; exact ha.2.le)
    (by rw [abs_of_pos hb.1]; exact hb.2.le) ?_
  have hd := (h.v.div h.H h.left.mass h.right.mass).diff
  rw [← shape_eq,← shape_eq,mul_one] at hd
  change |shape (A.r i)-shape (B.r i)| ≤ M^11*δ at hd
  have hm : 0 < M := h.H.pos
  have hh := (shape_inverse (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb)).2
  have hu : 1 ≤ M*(1-A.r i*B.r i) := h.left.gap.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_of_le_one_right ha.1.le hb.2.le) _) hm.le)
  have hv : |A.r i-B.r i| ≤ 2*M^12*δ := by
    linarith only [mul_le_mul_of_nonneg_left hu (abs_nonneg (A.r i-B.r i)),
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hd (by norm_num))) hm.le]
  exact hv.trans (mul_le_mul_of_nonneg_right (by
    rw [show M^13 = M*M^12 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [h.H.big]) (by positivity)) h.tiny.pos)

theorem Touch.branch (h : Touch A B i M δ) (he : 1 ≤ M*|A.r i-1/2|) :
    A.r i ≤ 1/2 ↔ B.r i ≤ 1/2 := by
  have hr := h.r.diff
  rw [mul_one] at hr
  have ht : |A.r i-B.r i| < |A.r i-1/2| := by
    apply lt_of_mul_lt_mul_left _ h.H.pos.le
    apply lt_of_lt_of_le _ he
    linarith only [mul_le_mul_of_nonneg_left hr h.H.pos.le,h.tiny.small (by decide : 14 ≤ 30)]
  rcases le_total (A.r i) (1/2) with ha|ha
  · rw [abs_of_nonpos (sub_nonpos.mpr ha),abs_lt] at ht
    exact iff_of_true ha (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr ha),abs_lt] at ht
    exact iff_of_false (by linarith) (by linarith)

theorem Touch.image (h : Touch A B i M δ) (hb : A.r i ≤ 1/2 ↔ B.r i ≤ 1/2) :
    Fit M δ 14 1 (kasner (A.r i)) (kasner (B.r i)) := by
  have hx := invert (A.observed i)
  have hy := invert (B.observed i)
  refine Fit.unit h.tiny.big h.tiny.pos (by rw [abs_of_pos hx.1.1]; exact hx.1.2)
    (by rw [abs_of_pos hy.1.1]; exact hy.1.2) ?_
  have he : inv (A.r i) = inv (B.r i) := by unfold inv; simp_rw [hb]
  have ht := distance (A.r i) hx.1.1.le hy.1.1.le
  rw [hx.2,he,hy.2,eq_div_iff (by have := hx.1.1; have := hy.1.1; positivity)] at ht
  rw [← ht,show M^14*δ = M^13*δ*M by ring]
  have hh := h.r.diff
  rw [mul_one] at hh
  exact mul_le_mul hh (by nlinarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2,h.H.big])
    (by have := hx.1.1; have := hy.1.1; positivity) (by have := h.H.pos; have := h.H.dist; positivity)

def idealSpeed (A : Train) (i : ℕ) := A.v i*(1-A.r i)
def slope (A : Train) (i : ℕ) :=
  G₀ A i*(A.v (i+1)+idealSpeed A i) + A.v (i+1)^2 +
    A.v (i+1)*idealSpeed A i + idealSpeed A i^2

theorem Landing.slope (h : Landing A (i+1) M) :
    1 ≤ M^2 * Transverse.slope A i := by
  have hu := mul_pos (A.vpos i) (sub_pos.mpr (A.observed i).2)
  have hv := A.vpos (i+1)
  have hg : 0 < G₀ A i := by unfold G₀; linarith [A.vlt i,A.vpos i]
  have hs := pow_le_pow_left₀ zero_le_one h.speed 2
  rw [one_pow,mul_pow] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
  unfold Transverse.slope idealSpeed
  linarith only [mul_nonneg hg.le (add_pos hv hu).le,
    mul_nonneg hv.le hu.le,sq_nonneg (A.v i*(1-A.r i))]

theorem speed_eq (h : Landing A (i+1) M) :
    A.v (i+1)-idealSpeed A i =
      (changeI A i - 2*lift A i*A.v (i+1)^2)/slope A i := by
  have hp : 0 < slope A i :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h.slope) (sq_nonneg _)
  rw [eq_div_iff hp.ne']
  have he := factored (A.vpos i) (show A.v i < G₀ A i by unfold G₀; linarith [A.vlt i])
    (A.v (i+1)) (lift A i)
  dsimp only at he
  rw [show G₀ A i/2+A.v i/2 = A.H i by unfold G₀; ring] at he
  exact he

theorem Landing.shape_gap (h : Landing A (i+1) M) :
    1 ≤ M^1*(1-A.r (i+1)*kasner (A.r i)) := by
  rw [pow_one]
  exact h.gap.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_of_le_one_right (A.observed _).1.le (invert (A.observed i)).1.2) _) h.Mpos.le)

def slip (A : Train) (i : ℕ) := A.v (i+1)-idealSpeed A i

theorem defect_eq (h : Landing A (i+1) M) :
    defect A.r i =
    (slip A i - (lift A i-slip A i/2)*shape (kasner (A.r i))) / A.H (i+1) *
      ((1+A.r (i+1)^2)*(1+kasner (A.r i)^2)) / (2*(1-A.r (i+1)*kasner (A.r i))) := by
  have hu : (G₀ A i-idealSpeed A i)/2*shape (kasner (A.r i)) = idealSpeed A i := by
    have he := (ideal_shape (A.vpos i)
      (show A.v i < G₀ A i by unfold G₀; linarith [A.vlt i])).2
    rw [show G₀ A i/2+A.v i/2 = A.H i by unfold G₀; ring] at he
    exact he
  have hp := (A.vpos (i+1)).trans (A.vlt (i+1))
  have hg := pos_of_mul_pos_right (zero_lt_one.trans_le h.shape_gap) (pow_nonneg h.Mpos.le 1)
  have he :
      (slip A i - (lift A i-slip A i/2)*shape (kasner (A.r i))) / A.H (i+1) =
        shape (A.r (i+1))-shape (kasner (A.r i)) := by
    rw [div_eq_iff hp.ne',sub_mul _ _ (A.H (i+1)),shape_eq,div_mul_cancel₀ _ hp.ne']
    unfold slip lift
    unfold G₀ at hu
    linarith only [hu]
  rw [he,shape_sub,div_mul_cancel₀ _ (by positivity)]
  unfold defect
  field_simp

theorem Touch.ideal (h : Touch A B i M δ) :
    Fit M δ 20 1 (idealSpeed A i) (idealSpeed B i) :=
  h.v.times ((Fit.const h.H.big h.H.dist (x := 1) (by norm_num)).sub h.r)

theorem Touch.slope_fit (h : Touch A B i M δ) (k : Touch A B (i+1) M δ) :
    Fit M δ 115 1 (slope A i) (slope B i) := by
  have hf := ((Fit.const h.H.big h.H.dist (x := 2) (by norm_num)).times h.H).sub h.v
  exact (((hf.times (k.v.add h.ideal)).add k.v.sq).add (k.v.times h.ideal)).add h.ideal.sq

theorem slip_fit (p : Pair A B i u t σ) (h : Touch A B i (cost u) (delta A.o B.o))
    (k : Touch A B (i+1) (cost u) (delta A.o B.o)) :
    Fit (cost u) (delta A.o B.o) 164 (exp (-(2*t))) (slip A i) (slip B i) := by
  have hc := Fit.const h.H.big h.H.dist (x := 2) (by norm_num)
  have hn := p.change_fit.sub ((hc.scaleBy p.lift_fit).times k.v.sq)
  unfold slip
  rw [speed_eq k.left,speed_eq k.right]
  exact hn.div (h.slope_fit k) k.left.slope k.right.slope

theorem defect_fit (p : Pair A B i u t σ)
    (h : Touch A B i (cost u) (delta A.o B.o))
    (k : Touch A B (i+1) (cost u) (delta A.o B.o)) (hb : A.r i ≤ 1/2 ↔ B.r i ≤ 1/2) :
    Fit (cost u) (delta A.o B.o) 491 (exp (-(2*t))) (defect A.r i) (defect B.r i) := by
  have hc := Fit.const h.H.big h.H.dist (x := 2) (by norm_num)
  have ho := Fit.const h.H.big h.H.dist (x := 1) (by norm_num)
  have hi := h.image hb
  have ha := slip_fit p h k
  have h2 : 1 ≤ cost u^0 * 2 := by norm_num
  have hh := p.lift_fit.sub (ha.div hc h2 h2)
  have he (x : ℝ) : 1 ≤ cost u^0 * (1+x^2) := by simp [sq_nonneg]
  have hy := ho.add hi.sq
  have hs := (hc.times hi).div hy (he _) (he _)
  have hf := (ha.sub (hh.times hs)).div k.H k.left.mass k.right.mass
  have hz := hf.times ((ho.add k.r.sq).times hy)
  have hw := hc.times (ho.sub (k.r.times hi))
  rw [defect_eq k.left,defect_eq k.right]
  exact hz.div hw (l := 1) (by linarith only [k.left.shape_gap]) (by linarith only [k.right.shape_gap])

end
end Tidal.Transverse
