import Tidal.Guard.Digit
import Tidal.Guard.Orbit

open Filter Topology Real
namespace Tidal.Guard
noncomputable section
open Tidal.Frame Tides Spectral Optics Precision
open scoped Matrix Classical Matrix.Norms.Frobenius

/-! Isolate the cubic invariant in an entry of order s^2 while
the largest entries are only of order 1/s. -/

-- For this symmetric trace-free matrix I = 4ab and J = 4d a^2.
private def form (d a b : ℂ) : Frame.Sym ℂ :=
  ⟨d,-Complex.I*d,a+b,-d,Complex.I*(a-b),0⟩

private def block (d a b : ℂ) : Mat := Matrix.of (form d a b).entry

private theorem tide (d a b : ℂ) : Tide (block d a b) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp [block,form,Matrix.trace,Fin.sum_univ_three,Frame.Sym.entry]

private theorem invariants_block (d a b : ℂ) :
    Dial.I (block d a b) = 4*a*b ∧ Dial.J (block d a b) = 4*d*a^2 := by
  have h := invariants (form d a b) (by simp [form])
  have hi : I (form d a b) = 4*a*b := by
    simp [I,minor,form,mul_pow]
    ring
  have hj : J (form d a b) = 4*d*a^2 := by
    simp [J,minor,form,mul_pow]
    linear_combination -2*d*(a+b)*(a-b)*Complex.I_sq
  rw [Dial.I,Dial.J,block,h.1,h.2,hi,hj]
  constructor <;> ring

private def family (I J s : ℂ) := block (J/4*s^2) s⁻¹ (I/4*s)

private theorem fixed (I J : ℂ) {s : ℂ} (hs : s ≠ 0) :
    Dial.I (family I J s) = I ∧ Dial.J (family I J s) = J := by
  unfold family
  rw [(invariants_block ..).1,(invariants_block ..).2]
  constructor <;> field_simp

private theorem near (I J L : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ K > 0, ∀ ε > 0, ∀ᶠ b : ℝ in atTop, ∃ s : ℂ, s ≠ 0 ∧
      let V := family I J s
      let Δ := weight (V-family I L s)
      R*(1+weight V) ≤ b ∧ b^2*Δ ≤ K ∧ (1+weight V)*Δ ≤ ε := by
  let f (s : ℂ) := block (J/4*s^3) 1 (I/4*s^2)
  let D := block ((J-L)/4) 0 0
  let q (s : ℂ) := ‖s‖+weight (f s)
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f,block,form,Frame.Sym.entry] <;> fun_prop
  have hq : Continuous q := continuous_norm.add (continuous_weight.comp hf)
  have hd : 0 ≤ weight D := sqrt_nonneg _
  let r := R*(q 0+1)
  have hr : 0 < r := by
    have hh : 0 ≤ q 0 := add_nonneg (norm_nonneg _) (sqrt_nonneg _)
    unfold r; positivity
  refine ⟨r^2*weight D+1,by positivity,fun ε hε => ?_⟩
  have h₁ : ContinuousAt (fun s => q s*‖s‖*weight D) 0 :=
    ((hq.mul continuous_norm).mul continuous_const).continuousAt
  simp only [ContinuousAt,norm_zero,mul_zero,zero_mul] at h₁
  have ht : Tendsto (fun b : ℝ => ((r/b:ℝ):ℂ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := r) tendsto_id).ofReal
  filter_upwards [eventually_gt_atTop 0,(h₁.comp ht).eventually (gt_mem_nhds hε),
    ((hq.tendsto 0).comp ht).eventually (gt_mem_nhds (lt_add_one (q 0)))] with b hb ha hu
  let s : ℂ := ↑(r/b)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn : ‖s‖ = r/b := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have he : f s = s • family I J s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f,family,block,form,Frame.Sym.entry] <;>
      field_simp
  have hx : family I J s - family I L s = s^2 • D := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,family,block,form,Frame.Sym.entry] <;> ring
  have hw : q s = ‖s‖*(1+weight (family I J s)) := by
    simp only [q,he,Precision.frobenius,norm_smul]; ring
  have hm : weight (family I J s-family I L s) = ‖s‖^2*weight D := by
    rw [hx,Precision.frobenius,Precision.frobenius,norm_smul,norm_pow]
  change q s*‖s‖*weight D < ε at ha
  change q s < q 0+1 at hu
  rw [hw] at ha hu
  refine ⟨s,hs,?_⟩
  dsimp only
  rw [hm]
  refine ⟨?_,?_,?_⟩
  · rw [hn,div_mul_eq_mul_div,div_lt_iff₀ hb] at hu
    unfold r at hu
    apply (mul_le_mul_iff_right₀ (by
      have : 0 ≤ q 0 := add_nonneg (norm_nonneg _) (sqrt_nonneg _)
      linarith :
      0 < q 0+1)).mp
    linarith only [hu]
  · rw [hn,← mul_assoc,← mul_pow,mul_div_cancel₀ _ hb.ne']
    exact (lt_add_one _).le
  · apply le_trans _ ha.le; exact le_of_eq (by ring)

private theorem inside {u : ℝ} (hu : 0 < u) {M N : Mat} (hp : 0 < ‖invariant M‖)
    (h : weight M * weight (M-N) ≤ u*‖invariant M‖/20) : Guard.Accept M N u := by
  have hm := hp.trans_le (shadow M)
  have hw : 0 < weight M := sqrt_pos.mpr hm
  apply (mul_le_mul_iff_right₀ hw).mp
  apply h.trans
  have hb := (Precision.bounds hm).2.1
  rw [contrast,div_right_comm,div_le_iff₀ hm] at hb
  rw [show weight M * (u/10*Precision.radius M*weight M) =
    u/10 * (Precision.radius M*weight M^2) by ring,square]
  linarith only [mul_le_mul_of_nonneg_left hb hu.le]

private theorem rotated {R : Mat} (h : Rᵀ*R = 1) (M : Mat) (k : ℕ) :
    Matrix.trace ((R*M*Rᵀ)^k) = Matrix.trace (M^k) := by
  rw [Gauge.rotate h,Matrix.trace_mul_cycle,h,Matrix.one_mul]

/-- Every sufficiently large boost cap allows any prescribed complex
index to be reported at fixed quadratic trace. The absolute error is
inverse quadratic in the cap, even inside any fixed relative guard.
The multiplier R can account for transport back to the launch. -/
theorem alter {W : Mat} (h : Tide W) (he : Outside (special W)) (z : ℂ)
    {R : ℝ} (hR : 0 < R) :
    ∃ K > 0, ∀ u > 0, ∀ᶠ b : ℝ in atTop, ∃ (v : Particle.Velocity) (N : Mat),
      v.unit ∧ R*v.G ≤ b ∧ Tide N ∧ Accept (turn v W) N u ∧
      b^2 * weight (turn v W-N) ≤ K ∧
      invariant N = invariant (turn v W) ∧ invariant N ≠ 0 ∧ special N = z := by
  obtain ⟨L,hL⟩ := IsAlgClosed.exists_pow_nat_eq (z/special W) two_pos
  let i := Dial.I W
  let j := Dial.J W
  let q := L*j
  obtain ⟨C,hC,hc⟩ := transport h he
  obtain ⟨K,hK,hb⟩ := near i j q (mul_pos hR (sqrt_pos.mpr hC))
  refine ⟨K,hK,fun u hu => ?_⟩
  have hp := signal he
  filter_upwards [hb (u*‖invariant W‖/20) (by positivity)] with b H
  obtain ⟨s,hs,h₃,h₄,h₅⟩ := H
  let V := family i j s
  let X := family i q s
  have hx : Tide X := tide ..
  have hv : Tide V := tide ..
  obtain ⟨v,hunit,hv',R,hr,e⟩ := hc V hv (fixed i j hs).1 (fixed i j hs).2
  let N := R*X*Rᵀ
  have hn : Tide N := by
    constructor
    · rw [show N = R*X*Rᵀ from rfl,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hx.sym,
        Matrix.mul_assoc]
    change (R*X*Rᵀ).trace = 0
    rw [Matrix.trace_mul_cycle,hr.ortho,one_mul,hx.free]
  have hm : invariant (turn v W) = invariant W := rotated (Boost.orthogonal hunit) W 2
  have h₁ : invariant N = invariant W := by
    change Matrix.trace ((R*X*Rᵀ)^2) = _
    rw [rotated hr.ortho]
    exact (div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp (fixed i q hs).1
  have h₂ : Matrix.trace (N^3) = L*Matrix.trace (W^3) := by
    change Matrix.trace ((R*X*Rᵀ)^3) = _
    rw [rotated hr.ortho]
    have heq : Dial.J X = L * Dial.J W := (fixed i q hs).2
    unfold Dial.J at heq
    linear_combination 3*heq
  have hw : weight (turn v W) = weight V := by rw [e,weight,weight,Gauge.power_eq hr]
  have hd : weight (turn v W-N) = weight (V-X) := by
    rw [e,show N = R*X*Rᵀ from rfl,← sub_mul,← mul_sub,weight,weight,Gauge.power_eq hr]
  refine ⟨v,N,hunit,?_,hn,inside hu (hm.symm ▸ hp) ?_,by rw [hd]; exact h₄,
    h₁.trans hm.symm,by rw [h₁]; exact norm_pos_iff.mp hp,?_⟩
  · apply le_trans _ h₃
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hR.le
    have hw' : 0 ≤ weight V := sqrt_nonneg _
    rw [← sq_le_sq₀ hunit.1.le (by positivity),mul_pow,sq_sqrt hC.le]
    exact hv'
  · rw [hw,hd,hm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (show 0 ≤ weight (V-X) from sqrt_nonneg _)).trans h₅
  change 6*Matrix.trace (N^3)^2/invariant N^3 = _
  rw [h₁,h₂,mul_pow,hL]
  calc
    _ = z/special W * special W := by unfold special invariant; ring
    _ = _ := div_mul_cancel₀ _ he.ne

end
end Tidal.Guard
