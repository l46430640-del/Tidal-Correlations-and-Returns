import Tidal.LongWave.Crossing

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongWave
noncomputable section
open scoped NNReal

open Real Turn Flux
open scoped ENNReal
variable {C L a b t v u s d h r q T : ℝ} {o : Orbit} {x : State} {K : Set State}
  {i k m : ℕ}
variable {δ : ℝ} {y z : State}

def slide (T : ℝ) (x : State) := ![x 0+T,x 1,x 2,x 3,x 4]

theorem shift (T : ℝ) : slide T = fun x : State => x + ![T,0,0,0,0] := by
  funext x i
  fin_cases i <;> simp [slide]

theorem recover (T : ℝ) (x : State) : slide T (slide (-T) x) = x := by
  funext i
  fin_cases i <;> simp [slide]

theorem monotone (hT : 0 ≤ T) (x : State) :
    State.h (slide T x) ≤ State.h x := by
  have hn : 0 < State.n x := exp_pos _
  have he : exp (-(x 0+T)) ≤ exp (-x 0) := exp_le_exp.mpr (by linarith)
  change State.n x + (x 2^2+(exp (-(x 0+T))*sinh (x 1))^2+State.φ x)/(4*State.n x) ≤
    State.n x + (x 2^2+(exp (-x 0)*sinh (x 1))^2+State.φ x)/(4*State.n x)
  rw [mul_pow,mul_pow]
  gcongr

def window (y : State) (r t : ℝ) :=
  ball y r ∩ {x | 0 < x 0} ∩ {x | x 1 ∈ Ioo (-t) 0}

theorem open_window (y : State) (r t : ℝ) : IsOpen (window y r t) :=
  (isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))).inter
    (isOpen_Ioo.preimage (continuous_apply 1))

theorem positive (h₀ : y 0 = 0) (h₁ : y 1 = 0) (hr : 0 < r) (ht : 0 < t) :
    0 < volume (window y r t) := by
  obtain ⟨d,hd,hh⟩ := exists_between (lt_min hr ht)
  rw [lt_min_iff] at hh
  refine (open_window ..).measure_pos _ ⟨y+![d,-d,0,0,0],⟨?_,by change 0 < y 0+d; rwa [h₀,zero_add]⟩,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,pi_norm_lt_iff hr]
    intro i
    fin_cases i <;> simp [abs_of_pos hd,hr,hh.1]
  change y 1 + -d ∈ Ioo (-t) 0
  simpa [h₁] using And.intro hh.2 hd

def crossData (x : State) : State := ![0,0,x 2,x 3,x 4]

theorem section_slide (T : ℝ) (x : State) : crossData (slide T x) = crossData x := by
  rfl

theorem project (x y : State) : dist (crossData x) (crossData y) ≤ dist x y := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg dist_nonneg]
  intro i
  have hh := norm_le_pi_norm (x-y)
  rw [dist_eq_norm]
  fin_cases i
  · simp [crossData]
  · simp [crossData]
  · exact hh 2
  · exact hh 3
  exact hh 4

theorem window_small (h₀ : y 0 = 0) (hp : 2*a < y 2) (ha : 0 < a)
    (hn : a < State.n y) (hh : State.h y < C) (hd : 0 < d) :
    ∃ r ∈ Ioo 0 d, ∀ t x, x ∈ window y r t →
      x 0 ∈ Ico 0 a ∧ 2*a ≤ x 2 ∧ a ≤ State.n x ∧ State.h x ≤ C := by
  have he : ∀ᶠ x in 𝓝 y, x 0 < a ∧ 2*a < x 2 ∧ a < State.n x ∧ State.h x < C :=
    ((continuous_apply 0).continuousAt.eventually (gt_mem_nhds (h₀.trans_lt ha))).and
      (((continuous_apply 2).continuousAt.eventually (lt_mem_nhds hp)).and
        ((Selection.cont_n.continuousAt.eventually (lt_mem_nhds hn)).and
          (Selection.cont_h.continuousAt.eventually (gt_mem_nhds hh))))
  obtain ⟨s,hs,he'⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨r,hr,hw⟩ := exists_between (lt_min hd hs)
  rw [lt_min_iff] at hw
  refine ⟨r,⟨hr,hw.1⟩,fun t x hx => ?_⟩
  obtain ⟨hx₀,h₁,h₂,h₃⟩ := he' (ball_subset_ball hw.2.le hx.1.1)
  exact ⟨⟨hx.1.2.le,hx₀⟩,h₁.le,h₂.le,h₃.le⟩

end
end Tidal.LongWave
