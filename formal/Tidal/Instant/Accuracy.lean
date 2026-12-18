import Tidal.Instant.Visit

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! Exponential relative accuracy in the area time of the
event itself, for arbitrary sequences of late events. -/

open Flux

def Accurate {ι : Type} (l : Filter ι) (T f : ι → ℝ) :=
  ∃ c > 0, ∀ᶠ i in l, |f i-1| ≤ exp (-(c*Xi (T i)))

variable {ι : Type} {l : Filter ι} {T f : ι → ℝ}

theorem Accurate.tends (ha : Accurate l T f) (ht : Tendsto T l atTop) : Tendsto f l (𝓝 1) := by
  obtain ⟨c,hc,he⟩ := ha
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (by simpa only [norm_eq_abs] using! he)
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((xi_top.comp ht).const_mul_atTop hc)))

theorem compare_area {X Y : ℝ} (hx : 4 < X) (hy : X/2 ≤ Y) (hz : Y ≤ 2*X) :
    Xi Y ≤ 8*Xi X := by
  have hx' : 1 < X := by linarith
  have hy' : 1 < Y := by linarith
  have hh : X ≤ Y^2 := by nlinarith
  have he := log_le_log (zero_lt_one.trans hx') hh
  rw [log_pow,Nat.cast_ofNat] at he
  have ho := pow_le_pow_left₀ (log_nonneg hx'.le) he 2
  rw [Xi,Xi,← mul_div_assoc,div_le_div_iff₀ (pow_pos (log_pos hy') 2) (pow_pos (log_pos hx') 2)]
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg (log X)),
    mul_le_mul_of_nonneg_left ho (zero_le_one.trans hx'.le)]

variable {s : Scale ι} {b : Train} {a : Mark} {p : ℝ → Plane}
  {C δ : ℝ} {t u : ι → ℝ} {j : ι → ℕ}

theorem current_area (ht : Tendsto (current (fun _ => b) j) l atTop)
    (hw : ∀ᶠ i in l, Window b (j i) (t i) C) :
    Tendsto (fun i => b.o.T (t i)) l atTop ∧
    ∀ᶠ i in l, Xi (b.o.T (t i)) ≤ 8*Xi (b.T (j i)) := by
  have hs : ∀ᶠ i in l, 4 < b.T (j i) ∧ b.T (j i)/2 ≤ b.o.T (t i) ∧ b.o.T (t i) ≤ 2*b.T (j i) := by
    filter_upwards [hw,ht.eventually (eventually_gt_atTop 4),
      ht.eventually (Selection.log_dominated 5 (256*C))] with i hi h₁ h₂
    unfold current at h₁ h₂
    refine ⟨h₁,?_⟩
    constructor <;> linarith only [(abs_le.mp hi.area).1,(abs_le.mp hi.area).2,h₂,h₁]
  refine ⟨?_,hs.mono fun _ h => compare_area h.1 h.2.1 h.2.2⟩
  exact tendsto_atTop_mono' _ (hs.mono fun _ h => h.2.1) (ht.atTop_div_const two_pos)

theorem accurate (ht : Tendsto (current (fun _ => b) j) l atTop)
    (hw : ∀ᶠ i in l, Window b (j i) (t i) C)
    (h : ∀ s : Scale ι, ↑s.u ≤ l → Visit s b j t C → Read s (fun i => f i-1) 0) :
    Accurate l (fun i => b.o.T (t i)) f := by
  obtain ⟨c,hc,he⟩ := uniform (f := fun i => f i-1) (xi_top.comp ht) (fun u hu =>
    h _ hu (visit (ht.mono_left hu) (hw.filter_mono hu)))
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [he,(current_area ht hw).2] with i hi hh
  exact hi.trans (exp_le_exp.mpr (by
    simp only [Function.comp_apply,current]; linarith only [mul_le_mul_of_nonneg_left hh hc.le]))

theorem crest_le {i k : ℕ} {y : ℝ} (hk : i < k) (hy : y ∈ arc b k) :
    crest b i ≤ y :=
  arc_order hk (right_mem_Icc.mpr ((left b i).2.trans (Pulse.top b i).1.1.le)) hy

end
end Tidal.Instant
