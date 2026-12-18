import Tidal.Flux.Zero

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! A strip in log n at fixed momentum. Translation in just that
coordinate makes its volume independent of the center function. -/

abbrev Base := Fin 3 → ℝ

def block (N P Q : ℝ) : Set Base := Icc ![0,-P,-Q] ![4*N,P,Q]

def strip (N P Q R : ℝ) (g : ℝ → ℝ) : Set (ℝ × Base) :=
  {z | z.2 ∈ block N P Q ∧ |z.1-g (z.2 1)| ≤ R}

def unpack : Screen ≃ᵐ ℝ × Base := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 2

variable {C N P Q R : ℝ} {g : ℝ → ℝ} {b : ℕ} {K : Set State}

theorem strip_meas (hg : Measurable g) : MeasurableSet (strip N P Q R g) := by
  have hb : MeasurableSet (block N P Q) := measurableSet_Icc
  have hf : Measurable (fun z : ℝ × Base => |z.1-g (z.2 1)|) :=
    continuous_abs.measurable.comp (measurable_fst.sub
      (hg.comp ((measurable_pi_apply (1 : Fin 3)).comp measurable_snd)))
  exact (measurable_snd hb).inter (measurableSet_le hf (measurable_const (a := R)))
theorem strip_vol (hg : Measurable g) (hN : 0 < N) (hP : 0 < P) (_hQ : 0 < Q) (hR : 0 < R) :
    volume (unpack ⁻¹' strip N P Q R g) = ENNReal.ofReal (32*R*N*P*Q) := by
  have hv : MeasurePreserving unpack volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 2
  rw [hv.measure_preimage_equiv]
  have he : volume (strip N P Q R g) = volume (Icc (-R) R ×ˢ block N P Q) := by
    change ((volume : Measure ℝ).prod volume) _ = ((volume : Measure ℝ).prod volume) _
    rw [Measure.prod_apply_symm (strip_meas hg),Measure.prod_apply_symm
      (measurableSet_Icc.prod (show MeasurableSet (block N P Q) from measurableSet_Icc))]
    apply lintegral_congr
    intro y
    by_cases h : y ∈ block N P Q
    · have hu : (fun x => (x,y)) ⁻¹' strip N P Q R g = Icc (g (y 1)-R) (g (y 1)+R) := by
        ext x
        simp only [mem_preimage,strip,mem_ofPred_eq,h,true_and,mem_Icc,abs_le]
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      rw [hu,Real.volume_Icc,show g (y 1)+R-(g (y 1)-R) = R-(-R) by ring]
      have hh : (fun x => (x,y)) ⁻¹' (Icc (-R) R ×ˢ block N P Q) = Icc (-R) R := by
        ext; simp [h]
      rw [hh,Real.volume_Icc]
    · simp [strip,h]
  rw [he]
  change ((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod,Real.volume_Icc,block,Real.volume_Icc_pi]
  simp only [Fin.prod_univ_succ,Finset.prod_empty,Finset.univ_eq_empty,mul_one]
  change ENNReal.ofReal (R-(-R))*(ENNReal.ofReal (4*N-0)*
    (ENNReal.ofReal (P-(-P))*ENNReal.ofReal (Q-(-Q)))) = _
  simp only [sub_neg_eq_add,sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def radius (b : ℕ) := 1/(width b^9)
def center (c p : ℝ) := log (|p| * c/2)
def near (c C : ℝ) (b : ℕ) := {x : State |
  x 1 = 0 ∧ Envelope C b x ∧ |x 3-center c (x 2)| ≤ 48*radius b}

theorem near_rare (hc : 1 ≤ C) (c : ℝ) : Rare (near c C) := by
  refine ⟨6144*C^3,?_⟩
  intro K hK hw b
  let U := unpack ⁻¹' strip (scale b) (C/scale b) (C*scale b*width b^3) (48*radius b) (center c)
  have hs := scale_pos b
  have hh := width_pos b
  have hu : 0 < radius b := by unfold radius; positivity
  have hv : 0 < C/scale b := by positivity
  have h0 : reaches K (near c C b) ⊆ hits K 1 0 (2*(C/scale b)) U := by
    rintro x ⟨hx,t,ht,hz,h,he⟩
    refine ⟨hx,t,ht,hz,show |flow t x 2| < 2*(C/scale b) by linarith [h.p],?_,he⟩
    constructor <;> intro j <;> fin_cases j
    · exact hs.le.trans h.time.1
    · exact (abs_le.mp h.p).1
    · exact (abs_le.mp h.twist).1
    · exact h.time.2.le
    · exact (abs_le.mp h.p).2
    · exact (abs_le.mp h.twist).2
  refine (measure_mono h0).trans ((flux hK hw (by positivity)).trans ?_)
  have hm : Measurable (center c) := ((continuous_abs.measurable.mul_const c).div_const 2).log
  unfold U
  rw [strip_vol hm hs hv (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hr := root_pos b
  have hl : root b ≤ width b^6 :=
    (root_le b).trans (pow_le_pow_right₀ (width_one b) (by decide))
  unfold radius
  field_simp
  linarith

def Level (c : ℝ) := c ∈ Icc (1/2 : ℝ) 1

def Avoid (x : State) (c : ℝ) :=
  ∀ C : ℕ, 1 ≤ (C:ℝ) → ∀ᶠ b in atTop, ∀ t ≥ 0,
    let y := flow t x
    y ∉ slow C b ∧ y ∉ hot C b ∧ y ∉ near c C b ∧ y ∉ near (1/c) C b

theorem avoid_ae (c : ℝ) : ∀ᵐ x ∂volume, Avoid x c := by
  unfold Avoid
  apply ae_all_iff.mpr
  intro C
  by_cases hc : 1 ≤ (C:ℝ)
  · filter_upwards [(slow_rare hc).eventually,(hot_rare hc).eventually,
      (near_rare hc c).eventually,(near_rare hc (1/c)).eventually] with x hs hh h1 h2 _
    filter_upwards [hs,hh,h1,h2] with b hs hh h1 h2 t ht
    exact ⟨hs _ ht,hh _ ht,h1 _ ht,h2 _ ht⟩
  simp [hc]

end
end Tidal.Flux
