import Tidal.Bounds.Late

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ} {ε : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : α → E}

/-- Exponential accuracy, allowing the rate to decrease a finite number of times. -/
def Tiny (s : Scale α) (A : α → ℝ) (f : α → E) :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in s.l, ‖f i‖ ≤ Real.exp (-c*A i)

namespace Tiny
variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  {u : α → F} {v : α → G}

theorem zero (s : Scale α) (A : α → ℝ) : Tiny s A (fun _ => (0:E)) :=
  ⟨1,zero_lt_one,.of_forall fun _ => by rw [norm_zero]; exact (Real.exp_pos _).le⟩

theorem mono (hf : Tiny s A f) (h : ∀ᶠ i in s.l, ‖u i‖ ≤ ‖f i‖) :
    Tiny s A u := by
  obtain ⟨c,hc,hf⟩ := hf
  exact ⟨c,hc,(h.and hf).mono fun _ hi => hi.1.trans hi.2⟩

theorem congr (hf : Tiny s A f) (h : f =ᶠ[s.l] g) : Tiny s A g :=
  hf.mono (h.mono fun _ hi => le_of_eq (congrArg norm hi.symm))

theorem pull (hf : Tiny s A f) {p : β → α} (k : Over s t p) :
    Tiny t (fun i => A (p i)) (fun i => f (p i)) := by
  obtain ⟨c,hc,hf⟩ := hf
  exact ⟨c,hc,k.tends.eventually hf⟩

theorem small (hf : Tiny s A f) (h : Late s A) (a : ℝ) :
    ∀ᶠ i in s.l, ‖f i‖ ≤ s.size a i := by
  obtain ⟨c,hc,hf⟩ := hf
  exact (hf.and (h.lower a hc)).mono fun _ hi => hi.1.trans hi.2

theorem bounded (hf : Tiny s A f) (h : Late s A) : Bounded s f := ⟨0,hf.small h 0⟩

theorem tends (hf : Tiny s A f) (h : Late s A) : Tendsto f s.l (𝓝 0) :=
  squeeze_zero_norm' (hf.small h (-1)) (s.shrinks zero_lt_one)

theorem product (hf : Tiny s A f) (h : Late s A) (hu : Bounded s u)
    (hv : ∀ᶠ i in s.l, ‖v i‖ ≤ ‖f i‖ * ‖u i‖) : Tiny s A v := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hv,hf,hu.subexp h (half_pos hc)] with i hi hf' hu'
  refine hi.trans ((mul_le_mul hf' hu' (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem weak (hf : Tiny s A f) (h : Late s A) :
    ∃ c : ℝ, 0 < c ∧ ∀ d, d ≤ c → ∀ᶠ i in s.l, ‖f i‖ ≤ Real.exp (-d*A i) := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,fun d hd => ?_⟩
  filter_upwards [hf,h.top.eventually (eventually_ge_atTop 0)] with i hi hi'
  exact hi.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) hi'))

theorem add (hf : Tiny s A f) (hg : Tiny s A g) (h : Late s A) :
    Tiny s A (fun i => f i + g i) := by
  obtain ⟨c,hc,hf⟩ := hf.weak h
  obtain ⟨d,hd,hg⟩ := hg.weak h
  have he : Tiny s A (fun i => Real.exp (-min c d*A i)) :=
    ⟨min c d,lt_min hc hd,.of_forall fun i => by simp [abs_of_pos (Real.exp_pos _)]⟩
  apply he.product h (Bounded.const s (2:ℝ))
  filter_upwards [hf _ (min_le_left c d),hg _ (min_le_right c d)] with i hi hj
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_two]
  exact (norm_add_le _ _).trans (add_le_add hi hj)

theorem neg (hf : Tiny s A f) : Tiny s A (fun i => -f i) :=
  hf.mono (.of_forall fun _ => (norm_neg _).le)

theorem sub (hf : Tiny s A f) (hg : Tiny s A g) (h : Late s A) :
    Tiny s A (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg h

theorem mul {K : Type*} [NormedRing K] {f g : α → K} (hf : Tiny s A f)
    (hg : Bounded s g) (h : Late s A) : Tiny s A (fun i => f i * g i) :=
  hf.product h hg (.of_forall fun _ => norm_mul_le _ _)

end Tiny

end
end Tidal.Bounds
