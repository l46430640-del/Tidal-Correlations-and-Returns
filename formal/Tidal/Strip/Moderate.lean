import Tidal.Strip.Regular

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {A : α → ℝ} {ε : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : α → E}

/-- Subexponential in the absolute time, allowing e.g. the linear growth
of a free Kasner line on the unbounded terminal interval. -/
def Moderate (s : Scale α) (A : α → ℝ) (f : α → E) : Prop :=
  ∀ ε > 0, ∀ᶠ i in s.l, ‖f i‖ ≤ Real.exp (ε*A i)

namespace Moderate

theorem of_bound (hf : Bounds.Bounded s f) (h : Late s A) : Moderate s A f :=
  fun _ hε => hf.subexp h hε

theorem const (h : Late s A) (c : E) : Moderate s A (fun _ => c) :=
  of_bound (.const _ _) h

theorem pull (hf : Moderate s A f) {p : β → α} (k : Over s t p) :
    Moderate t (fun i => A (p i)) (fun i => f (p i)) :=
  fun ε hε => k.tends.eventually (hf ε hε)

theorem add (hf : Moderate s A f) (hg : Moderate s A g) (h : Late s A) :
    Moderate s A (fun i => f i + g i) := by
  intro ε hε
  have h₂ := (const h (2:ℝ)) _ (half_pos hε)
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε),h₂] with i hi hj h₂
  rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₂
  apply (norm_add_le _ _).trans
  refine (add_le_add hi hj).trans ?_
  rw [← two_mul]
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem neg (hf : Moderate s A f) : Moderate s A (fun i => -f i) :=
  fun ε hε => (hf ε hε).mono fun i hi => by simpa only [norm_neg]

theorem sub (hf : Moderate s A f) (hg : Moderate s A g) (h : Late s A) :
    Moderate s A (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg h

theorem mul {K : Type*} [NormedRing K] {f g : α → K}
    (hf : Moderate s A f) (hg : Moderate s A g) : Moderate s A (fun i => f i * g i) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε),hg _ (half_pos hε)] with i hi hj
  refine (norm_mul_le _ _).trans ((mul_le_mul hi hj (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem product {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] {u : α → F}
    {v : α → G} (hf : Moderate s A f) (hu : Tiny s A u)
    (h : ∀ᶠ i in s.l, ‖v i‖ ≤ ‖u i‖ * ‖f i‖) : Tiny s A v := by
  obtain ⟨c,hc,hu⟩ := hu
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hu,hf _ (half_pos hc),h] with i hi hj hk
  refine hk.trans ((mul_le_mul hi hj (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

theorem time (h : Late s A) : Moderate s A (fun i => (A i : ℂ)) := by
  intro ε hε
  have hp := half_pos hε
  have hc := const h (ε/2)⁻¹ _ hp
  filter_upwards [hc,h.top.eventually (eventually_ge_atTop 0)] with i hi ha
  rw [Complex.norm_real,Real.norm_of_nonneg ha]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hi
  have hb : ε/2*A i ≤ Real.exp (ε/2*A i) := by linarith [Real.add_one_le_exp (ε/2*A i)]
  have he := mul_le_mul hi hb (mul_nonneg hp.le ha) (Real.exp_pos _).le
  rw [inv_mul_cancel_left₀ hp.ne',← Real.exp_add] at he
  exact he.trans (Real.exp_le_exp.mpr (by linarith))

end Moderate

end
end Tidal.Strip
