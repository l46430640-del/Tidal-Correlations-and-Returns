import Tidal.Warning.Zone

open Set Filter Topology Real MeasureTheory
namespace Tidal.Balance
noncomputable section
open BianchiIX Mixing Alternation
open Deviation (bit median mbit)
open Fresh (spell)
open Subsequence (letter)
open Spelling (tally alternating peak)
open scoped ENNReal Classical

/-- Densities are bounded only on the physical phase interval. -/
structure Law (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x ∈ J, 0 ≤ f x
  bound : ∃ b, ∀ x ∈ J, f x ≤ b

def load (f : ℝ → ℝ) (A : Set ℝ) := ∫ x in A, f x ∂phase

def flat (_ : ℝ) := (1 : ℝ)
def ray (p x : ℝ) := 1/(1+p*x)^2
def row (h x : ℝ) := 1/(h+x)^2
def bank (h x : ℝ) := squares (h+x)
def pool (x : ℝ) := 3*bank 3 x

variable {A B : Set ℝ} {f g : ℝ → ℝ} {p h c : ℝ}

theorem inside : ∀ᵐ x ∂phase, x ∈ J := ae_restrict_mem measurableSet_Ioo

theorem Law.int (hf : Law f) : Integrable f phase := by
  obtain ⟨b,hb⟩ := hf.bound
  refine (integrable_const b).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [inside] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.pos _ hx)]
  exact hb _ hx

theorem Law.nonneg (hf : Law f) (A : Set ℝ) : 0 ≤ load f A :=
  integral_nonneg_of_ae (ae_restrict_of_ae (inside.mono hf.pos))

theorem Law.mono (hf : Law f) (h : A ⊆ B) : load f A ≤ load f B :=
  setIntegral_mono_set hf.int.integrableOn (ae_restrict_of_ae (inside.mono hf.pos)) h.eventuallyLE

theorem Law.mul (hf : Law f) (hc : 0 ≤ c) : Law (fun x => c*f x) := by
  obtain ⟨b,hb⟩ := hf.bound
  exact ⟨measurable_const.mul hf.meas,fun x hx => mul_nonneg hc (hf.pos x hx),
    c*b,fun x hx => mul_le_mul_of_nonneg_left (hb x hx) hc⟩

theorem load_mul (c : ℝ) (f : ℝ → ℝ) (A : Set ℝ) :
    load (fun x => c*f x) A = c*load f A := integral_const_mul ..

theorem load_flat (A : Set ℝ) : load flat A = phase.real A := by
  simp [load,flat]

theorem Law.upper (hf : Law f) (hA : MeasurableSet A) (h : ∀ x ∈ J, x ∈ A → f x ≤ c) :
    load f A ≤ c*phase.real A := by
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae hf.int.integrableOn (integrable_const _) ?_
  filter_upwards [ae_restrict_of_ae inside,ae_restrict_mem hA] with x hx ha
  exact h x hx ha

theorem Law.lower (hf : Law f) (hA : MeasurableSet A) (h : ∀ x ∈ J, x ∈ A → c ≤ f x) :
    c*phase.real A ≤ load f A := by
  rw [mul_comm,← smul_eq_mul,← setIntegral_const]
  refine integral_mono_ae (integrable_const _) hf.int.integrableOn ?_
  filter_upwards [ae_restrict_of_ae inside,ae_restrict_mem hA] with x hx ha
  exact h x hx ha

theorem flat_law : Law flat := ⟨measurable_const,fun _ _ => zero_le_one,1,fun _ _ => le_rfl⟩

theorem ray_law (hp : p ∈ I) : Law (ray p) := by
  unfold ray
  refine ⟨by fun_prop,fun _ _ => by positivity,1,fun x hx => ?_⟩
  have := hp.1
  have := hx.1
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by nlinarith [mul_nonneg hp.1 hx.1.le]))

theorem row_law (hh : 1 ≤ h) : Law (row h) := by
  unfold row
  refine ⟨by fun_prop,fun _ _ => by positivity,1,fun x hx => ?_⟩
  have : 0 < h+x := by linarith [hx.1]
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith [hx.1]))

theorem squares_anti {a b : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) : squares b ≤ squares a := by
  apply hasSum_le _ (squares_sum (ha.trans hb)) (squares_sum ha)
  intro n
  have : 0 < a := by linarith
  gcongr

theorem bank_law (hh : 1 ≤ h) : Law (bank h) := by
  refine ⟨Measurable.tsum (fun i => by fun_prop),fun x _ => tsum_nonneg (fun _ => by positivity),
    squares h,fun x hx => squares_anti hh (le_add_of_nonneg_right hx.1.le)⟩

theorem pool_law : Law pool := (bank_law (by norm_num : (1:ℝ) ≤ 3)).mul (by norm_num : (0:ℝ) ≤ 3)

/-- Integrate a series of functions dominated by the Jacobians of full inverse digits. -/
theorem dominated {F : ℕ → ℝ → ℝ} {b : ℝ} (hm : ∀ n, Measurable (F n))
    (hb : ∀ n, ∀ x ∈ J, ‖F n x‖ ≤ 1/(1+(n:ℝ))^2*b)
    (he : ∀ x ∈ J, HasSum (fun n => F n x) (f x)) (A : Set ℝ) :
    HasSum (fun n => load (F n) A) (load f A) := by
  have hs := ((squares_sum le_rfl).mul_right b)
  refine hasSum_integral_of_dominated_convergence (F := F)
    (fun n _ => 1/(1+(n:ℝ))^2*b) (fun n => (hm n).aestronglyMeasurable)
    (fun n => ae_restrict_of_ae (inside.mono (hb n)))
    (.of_forall (fun _ => hs.summable)) (integrable_const _) (ae_restrict_of_ae (inside.mono he))

theorem bank_sum (hh : 1 ≤ h) (A : Set ℝ) :
    HasSum (fun i : ℕ => load (row (h+i)) A) (load (bank h) A) := by
  refine dominated (F := fun i : ℕ => row (h+i)) (b := 1)
    (fun i => (row_law (hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))).meas)
    (fun i x hx => ?_) (fun x hx => ?_) A
  · unfold row
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_one]
    gcongr 2
    linarith [hx.1]
  convert! squares_sum (show 1 ≤ h+x by linarith [hx.1]) using 1
  ext i
  unfold row
  ring

def arc (h : ℝ) (A : Set ℝ) := gaussInv h '' (A ∩ J)

theorem arc_meas (h : ℝ) (hA : MeasurableSet A) : MeasurableSet (arc h A) :=
  (measurableEmbedding_gaussInv _).measurableSet_image.mpr (hA.inter measurableSet_Ioo)

theorem arc_open (hh : 1 ≤ h) : arc h A ⊆ J := by
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩
  have : 1 < h+x := by linarith [hx.1]
  unfold gaussInv
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr this⟩

theorem arc_integral (hh : 1 ≤ h) (hA : MeasurableSet A) (f : ℝ → ℝ) :
    load f (arc h A) = load (fun x => row h x*f (gaussInv h x)) A := by
  rw [load,load,phase,Measure.restrict_restrict (arc_meas h hA),
    inter_eq_left.mpr (arc_open hh),Measure.restrict_restrict hA,arc,
    integral_image_eq_integral_abs_deriv_smul (f' := fun x => -1/(h+x)^2)
      (hA.inter measurableSet_Ioo) (fun x hx => (hasDerivAt_gaussInv hh hx.2.1.le).hasDerivWithinAt)
      (measurableEmbedding_gaussInv _).injective.injOn]
  simp [row,abs_div,sq_abs]

theorem arc_size (hh : 1 ≤ h) (hA : MeasurableSet A) :
    phase.real (arc h A) = load (row h) A := by
  rw [← load_flat,arc_integral hh hA]
  simp [flat]

end
end Tidal.Balance
