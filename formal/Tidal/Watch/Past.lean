import Tidal.Crossover.First

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! Integrate a nonnegative function of the first k digits against
an arbitrary nonnegative function of the remaining tail. -/

variable {k : ℕ} {α : Type*} {f : ℝ → α}

def Past (k : ℕ) (f : ℝ → α) :=
  ∀ x y, Point x → Point y → Agree k x y → f x = f y

theorem Past.mono {n : ℕ} (h : Past k f) (hn : k ≤ n) : Past n f :=
  fun _ _ hx hy he => h _ _ hx hy (he.mono hn)

theorem Past.const (h : Past k f) (w : GaussWords k) :
    ∃ v, ∀ᵐ x ∂phase.restrict (gaussCylinder w.val), f x = v := by
  by_cases he : ∃ x ∈ gaussCylinder w.val, Point x
  · obtain ⟨x,hx,hp⟩ := he
    refine ⟨f x,?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_gaussCylinder _),
      ae_restrict_of_ae point_ae] with y hy hq
    exact h _ _ hq hp (same_word.mpr ((hq.eq_word hy).trans (hp.eq_word hx).symm))
  refine ⟨f 0,?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_gaussCylinder _),
    ae_restrict_of_ae point_ae] with y hy hq
  exact (he ⟨_,hy,hq⟩).elim

theorem cylinders (k : ℕ) :
    ∀ᵐ x ∂phase, x ∈ ⋃ w : GaussWords k, gaussCylinder w.val := by
  filter_upwards [point_ae] with x hx
  exact mem_iUnion.mpr ⟨word x k,hx.mem _⟩

theorem split_lintegral (f : ℝ → ℝ≥0∞) (k : ℕ) :
    ∫⁻ x, f x ∂phase = ∑' w : GaussWords k, ∫⁻ x in gaussCylinder w.val, f x ∂phase := by
  rw [← lintegral_iUnion (fun _ => measurableSet_gaussCylinder _) (gaussWords_disjoint k),
    Measure.restrict_eq_self_of_ae_mem (cylinders k)]

theorem conditional {f g : ℝ → ℝ≥0∞} (hf : Past k f) (hg : Measurable g) :
    ∫⁻ x, f x * g (gaussMap^[k] x) ∂phase ≤
      2 * (∫⁻ x, g x ∂phase) * ∫⁻ x, f x ∂phase := by
  rw [split_lintegral _ k,split_lintegral f k,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun w => ?_
  obtain ⟨v,hv⟩ := hf.const w
  have he := lintegral_mono' (on_cylinder w) (le_refl g)
  rw [lintegral_map hg (measurable_gaussMap.iterate _),lintegral_smul_measure,smul_eq_mul] at he
  have h' : (fun x => f x * g (gaussMap^[k] x)) =ᵐ[phase.restrict (gaussCylinder w.val)]
      (fun x => v * g (gaussMap^[k] x)) := hv.mono fun _ h => congrArg (· * _) h
  rw [lintegral_congr_ae h',lintegral_congr_ae (show f =ᵐ[_] fun _ => v from hv),
    lintegral_const_mul v (show Measurable fun x => g (gaussMap^[k] x) from hg.comp (measurable_gaussMap.iterate _)),lintegral_const,
    Measure.restrict_apply_univ]
  exact (mul_le_mul_right he v).trans_eq (by ring)

def run (v : ℝ → ℝ) (n : ℕ) (x : ℝ) := birkhoffSum gaussMap v n x
def excess (v : ℝ → ℝ) (x : ℝ) := exp (v x) - 1
def weight (v : ℝ → ℝ) (n : ℕ) (x : ℝ) := ENNReal.ofReal (exp (run v n x))

variable {v : ℝ → ℝ}

theorem measurable_run (hv : Measurable v) (n : ℕ) : Measurable (run v n) :=
  Finset.measurable_fun_sum (Finset.range n) fun i _ => hv.comp (measurable_gaussMap.iterate i)

theorem Past.run (h : Past 1 v) (n : ℕ) : Past n (Watch.run v n) := by
  intro x y hx hy he
  unfold Watch.run birkhoffSum
  apply Finset.sum_congr rfl
  intro i hi
  exact h _ _ (hx.iter i) (hy.iter i) (he.shift (Finset.mem_range.mp hi))

theorem moment (hv : Measurable v) (hs : Past 1 v) (hp : ∀ x, 0 ≤ v x) (n : ℕ) :
    ∫⁻ x, weight v n x ∂phase ≤
      (1 + 2 * ∫⁻ x, ENNReal.ofReal (excess v x) ∂phase)^n := by
  induction n with
  | zero => simp [weight,run,birkhoffSum]
  | succ n ih =>
    have hm : Measurable (weight v n) := (measurable_run hv n).exp.ennreal_ofReal
    have he : Measurable fun x => ENNReal.ofReal (excess v x) :=
      (hv.exp.sub measurable_const).ennreal_ofReal
    have ha : Past n (weight v n) := by
      intro x y hx hy he
      rw [weight,weight,hs.run _ _ _ hx hy he]
    have hd : weight v (n+1) = fun x => weight v n x +
        weight v n x * ENNReal.ofReal (excess v (gaussMap^[n] x)) := by
      funext x
      have hn := exp_pos (run v n x)
      have h1 : 1 ≤ exp (v (gaussMap^[n] x)) := one_le_exp_iff.mpr (hp _)
      unfold weight run excess at *
      rw [birkhoffSum_succ,exp_add,← ENNReal.ofReal_mul hn.le,
        ← ENNReal.ofReal_add hn.le (by positivity)]
      congr 1
      ring
    rw [hd,lintegral_add_left hm,pow_succ',add_mul,one_mul]
    refine add_le_add ih ((conditional ha he).trans (mul_le_mul_right ih _))

theorem large_run {c : ℝ} (hc : 0 < c) (hv : Measurable v)
    (hs : Past 1 v) (hp : ∀ x, 0 ≤ v x)
    (hi : (∫⁻ x, ENNReal.ofReal (excess v x) ∂phase) ≤ ENNReal.ofReal (c/2)) (n : ℕ) :
    phase {x | 2*c*n ≤ run v n x} ≤ ENNReal.ofReal (exp (-c*n)) := by
  let r := exp (2*c*n)
  have hr : 0 < r := exp_pos _
  have h0 : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  have hm : Measurable (weight v n) := (measurable_run hv n).exp.ennreal_ofReal
  apply (ENNReal.mul_le_mul_iff_right h0.ne' ENNReal.ofReal_ne_top).mp
  have hl := mul_meas_ge_le_lintegral (μ := phase) hm (ENNReal.ofReal r)
  refine (mul_le_mul_right (measure_mono (fun x hx => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hx))) _).trans
    (hl.trans ((moment hv hs hp n).trans ?_))
  refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_right hi 2)) n).trans ?_
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul hr.le]
  apply ENNReal.ofReal_le_ofReal
  unfold r
  rw [← exp_add,show 2*c*n+ -c*n = n*c by ring,exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [add_one_le_exp c]

end
end Tidal.Watch
