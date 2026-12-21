import Tidal.Semicircle.Shape

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Semicircle
noncomputable section
open scoped NNReal

open Real Turn
variable {o : Orbit} {t u v x y c s a b η d H W θ : ℝ}

open Shadow Pulse
variable {w : Train} {i j : ℕ}

/-- The small parameter can be taken at the earlier of just two
points, the event and its adjacent zero. -/
structure Sector (w : Train) (i : ℕ) (t η : ℝ) : Prop where
  time : t ∈ arc w i
  small : η ∈ Icc (0:ℝ) 1
  size : cosh (w.o.s t)^2 ≤ w.o.amp (min (w.z i) t)*η^2

namespace Sector
variable (h : Sector w i t η)
include h

theorem initial : w.o.a ≤ min (w.z i) t := le_min (w.starts i) (active h.time)

theorem speed :
    w.v i^2-w.o.p t^2 ≤ w.v i^2*η^2 ∧
    |w.o.p t-w.o.p (w.z i)| ≤ w.v i*η^2 := by
  have hb : sinh (w.o.s t)^2 ≤ w.o.amp (min (w.z i) t)*η^2 := by
    linarith only [h.size,cosh_sq_sub_sinh_sq (w.o.s t)]
  have hp := w.o.amp_pos h.initial
  have hv := w.vpos i
  have he : w.v i^2-w.o.p t^2 ≤ w.v i^2*η^2 := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [Surge.speed_change h.time hp le_rfl,
      mul_le_mul_of_nonneg_left hb (sq_nonneg (w.v i))]
  refine ⟨he,?_⟩
  rw [← Surge.abs_dir w i, mul_sub,Surge.oriented_speed h.time,(orientation w i).2.1,
    abs_of_nonpos (sub_nonpos.mpr (Surge.speed_upper h.time)),neg_sub]
  apply le_of_mul_le_mul_left _ hv
  rw [← sq_abs (w.o.p t)] at he
  linarith only [he,mul_le_mul_of_nonneg_right (Surge.speed_upper h.time) (abs_nonneg (w.o.p t))]

theorem spectrum :
    |upper w.o t-upper w.o (w.z i)|+|lower w.o t-lower w.o (w.z i)| =
      |w.o.h t-w.H i| ∧ 2*|w.o.h t-w.H i| ≤ w.v i*η^2 := by
  refine ⟨variation (active h.time) (w.starts i),(Surge.energy_change h.time).trans ?_⟩
  have hp := h.speed.2
  rw [abs_sub_comm] at hp
  exact (abs_sub_abs_le_abs_sub _ _).trans hp

theorem size_wall :
    |w.o.j t| ≤ upperWall w.o t ∧ upperWall w.o t ≤ √(w.o.e t)*η := by
  have hu := active h.time
  have hg := h.size.trans (mul_le_mul_of_nonneg_right
    (w.o.amp_le h.initial (min_le_right _ _)) (sq_nonneg η))
  have hp := w.o.rpos hu
  have he := Surge.positive hu
  have hn := h.small.1
  refine ⟨(wall _ hu).1,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [upperWall,mul_pow,mul_pow,sq_sqrt he.le]
  rw [Orbit.amp,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hg
  rwa [mul_comm]

theorem pair :
    (1-η^2)*w.o.e t ≤ w.o.e (w.z i) ∧ (1-η^2)*w.o.e (w.z i) ≤ w.o.e t := by
  have he := Surge.positive (active h.time)
  have hj := pow_le_pow_left₀ (abs_nonneg _) (h.size_wall.1.trans h.size_wall.2) 2
  rw [sq_abs,mul_pow,sq_sqrt he.le] at hj
  have hv := pow_le_pow_left₀ (abs_nonneg _) (Surge.speed_upper h.time) 2
  rw [sq_abs] at hv
  rw [Surge.height]
  constructor
  · unfold Orbit.e at hj ⊢
    linarith only [hj,hv]
  unfold Orbit.e
  linarith only [h.speed.1,sq_nonneg (w.o.j t)]

theorem clock (hs : η < 1) :
    2*|log (shape w.o t)-log (Passage.Q w i)| ≤ -log (1-η^2) := by
  have hb : 0 < 1-η^2 := sub_pos.mpr (by nlinarith only [hs,h.small.1])
  have ht := active h.time
  have h₀ := w.starts i
  rw [← at_zero]
  rcases le_total (w.z i) t with hu|hu
  · have he := log_le_log (mul_pos hb (Surge.positive h₀)) h.pair.2
    rw [log_mul hb.ne' (Surge.positive h₀).ne'] at he
    linarith only [he,cost h₀ hu]
  have he := log_le_log (mul_pos hb (Surge.positive ht)) h.pair.1
  rw [log_mul hb.ne' (Surge.positive ht).ne'] at he
  rw [abs_sub_comm]
  linarith only [he,cost ht hu]

end Sector

end
end Tidal.Semicircle
