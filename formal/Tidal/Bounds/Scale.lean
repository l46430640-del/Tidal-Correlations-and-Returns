import Tidal.Jets.Prescription

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

/-- A common divergent logarithmic scale. For matching at time A we use
one such scale of size o(A) dominating all the finitely many input losses. -/
structure Scale (α : Type*) where
  l : Filter α
  log : α → ℝ
  top : Tendsto log l atTop

namespace Scale
variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}

def size (s : Scale α) (a : ℝ) (i : α) := Real.exp (a * s.log i)

theorem pos (s : Scale α) (a : ℝ) (i : α) : 0 < s.size a i := Real.exp_pos _

@[simp] theorem zero (s : Scale α) (i : α) : s.size 0 i = 1 := by simp [size]

theorem plus (s : Scale α) (a b : ℝ) (i : α) :
    s.size (a+b) i = s.size a i * s.size b i := by simp [size,add_mul,Real.exp_add]

theorem neg (s : Scale α) (a : ℝ) (i : α) : s.size (-a) i = (s.size a i)⁻¹ := by
  rw [size, neg_mul, Real.exp_neg]; rfl

theorem minus (s : Scale α) (a b : ℝ) (i : α) :
    s.size (a-b) i = s.size a i / s.size b i := by
  rw [sub_eq_add_neg,plus,neg,div_eq_mul_inv]

theorem mono (hi : 0 ≤ s.log i) (hab : a ≤ b) : s.size a i ≤ s.size b i :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hi)

theorem nonneg (s : Scale α) : ∀ᶠ i in s.l, 0 ≤ s.log i :=
  s.top.eventually (eventually_ge_atTop _)

theorem eventually_le (s : Scale α) (hab : a ≤ b) :
    ∀ᶠ i in s.l, s.size a i ≤ s.size b i := s.nonneg.mono fun _ hi => mono hi hab

theorem grows (s : Scale α) (ha : 0 < a) : Tendsto (s.size a) s.l atTop :=
  Real.tendsto_exp_atTop.comp (s.top.const_mul_atTop ha)

theorem shrinks (s : Scale α) (ha : 0 < a) : Tendsto (s.size (-a)) s.l (𝓝 0) := by
  simp only [show s.size (-a) = fun i => (s.size a i)⁻¹ from funext (s.neg a)]
  exact (s.grows ha).inv_tendsto_atTop

theorem absorb (s : Scale α) (C a : ℝ) :
    ∀ᶠ i in s.l, C * s.size a i ≤ s.size (a+1) i := by
  filter_upwards [(s.grows zero_lt_one).eventually (eventually_ge_atTop C)] with i hi
  rw [plus,mul_comm]
  exact mul_le_mul_of_nonneg_left hi (s.pos _ _).le

theorem ratio (s : Scale α) (a b c : ℝ) (h : c = a-b) (i : α) :
    s.size a i / s.size b i = s.size c i := by rw [h,minus]

end Scale

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {E : Type*} [NormedAddCommGroup E] {f g : α → E}

/-- A bound by a fixed power of the common scale. -/
def Bounded (s : Scale α) (f : α → E) := ∃ a : ℝ, ∀ᶠ i in s.l, ‖f i‖ ≤ s.size a i

namespace Bounded

theorem const (s : Scale α) (c : E) : Bounded s (fun _ => c) :=
  ⟨1,(s.grows zero_lt_one).eventually (eventually_ge_atTop ‖c‖)⟩

theorem mono (hg : Bounded s g) (h : ∀ᶠ i in s.l, ‖f i‖ ≤ ‖g i‖) : Bounded s f := by
  obtain ⟨a,ha⟩ := hg
  exact ⟨a,(h.and ha).mono fun _ hi => hi.1.trans hi.2⟩

theorem congr (hf : Bounded s f) (h : f =ᶠ[s.l] g) : Bounded s g :=
  hf.mono (h.mono fun _ hi => le_of_eq (congrArg norm hi.symm))

theorem pair (hf : Bounded s f) (hg : Bounded s g) :
    ∃ k, ∀ᶠ i in s.l, ‖f i‖ ≤ s.size k i ∧ ‖g i‖ ≤ s.size k i := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b, ?_⟩
  filter_upwards [ha,hb,s.nonneg] with i h₁ h₂ hi
  exact ⟨h₁.trans (Scale.mono hi (le_max_left _ _)),h₂.trans (Scale.mono hi (le_max_right _ _))⟩

theorem add (hf : Bounded s f) (hg : Bounded s g) : Bounded s (fun i => f i + g i) := by
  obtain ⟨k,hk⟩ := hf.pair hg
  refine ⟨k+1,?_⟩
  filter_upwards [hk,s.absorb 2 k] with i h h'
  exact (norm_add_le _ _).trans ((add_le_add h.1 h.2).trans (by rwa [← two_mul]))

theorem neg (hf : Bounded s f) : Bounded s (fun i => -f i) :=
  hf.mono (.of_forall fun _ => (norm_neg _).le)

theorem sub (hf : Bounded s f) (hg : Bounded s g) : Bounded s (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Bounded

end
end Tidal.Bounds
