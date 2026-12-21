import Tidal.Returns.UnitChange

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Returns
noncomputable section
open scoped NNReal

open Real Turn Turn.State Geometry Quadrature
variable {x : State} {A κ K c θ P : ℝ} {b : Marked.Base} {s r : Model} {o : Orbit}

open Replica
open Landing (clock)
variable {t u B β q : ℝ} {f : ℝ → State}

variable {d ε δ : ℝ} {w : Orbit}

theorem tiny (hε : 0 < ε) (h : Kinetic.Trial o ε) (hq : Kinetic.Critical q) :
    o.T 0 = 0 ∧ o.T (Kinetic.last q) ∈ Ioc (0:ℝ) (4*ε) := by
  have hz : o.T 0 = 0 := by rw [Orbit.T,h.area,log_one,neg_zero]
  have ht := hq.interval.1
  have hd := deriv_compare (f := o.T) (g := fun t => ε*t) ht.le fun u hu =>
    ⟨_,_,o.dT (h.domain hu.1),(hasDerivAt_id' u).const_mul ε,by
      rw [mul_one]; exact (h.bounds hu.1).2.1⟩
  refine ⟨hz,hz.symm.trans_lt (o.T_strict h.init.le (h.domain ht.le) ht),?_⟩
  linarith only [hd,hz,mul_le_mul_of_nonneg_left hq.interval.2 hε.le]

theorem violation (hq : Kinetic.Critical q) (hc : q^2 < β) (hδ : 0 < δ) (d : ℝ) :
    ∃ (w : Orbit) (u : ℝ), w.a = 0 ∧ w.T 0 = d ∧ w.s 0 = 0 ∧ 0 < u ∧
      w.T u ∈ Ioo d (d+δ) ∧ Kinetic.work w β 0 u < 0 ∧
      (1-β+β*(w.R u/w.R 0)^2)*w.amp u < w.amp 0 := by
  have hb := (sq_nonneg q).trans_lt hc
  obtain ⟨ε,hp,he⟩ := exists_between
    (show (0:ℝ) < min (1/16) (min (δ/4) ((β-q^2)/(104+16*β))) from
      lt_min (by norm_num) (lt_min (by positivity) (div_pos (sub_pos.mpr hc) (by positivity))))
  obtain ⟨h₀,h₁,h₂⟩ := (lt_min_iff.mp he).imp_right lt_min_iff.mp
  obtain ⟨o,h⟩ := Kinetic.trial hp
  obtain ⟨hw,hr⟩ := hq.counter hc h (by linarith only [h₀])
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp h₂)
  obtain ⟨hz,hz₁,hz₂⟩ := tiny hp h hq
  obtain ⟨w,ha⟩ := change h.init d
  let u := Kinetic.last q/exp (-d)
  have hu : 0 < u := div_pos hq.interval.1 (exp_pos _)
  have hi : exp (-d)*u = Kinetic.last q := mul_div_cancel₀ _ (exp_pos _).ne'
  have hh : w.s 0 = o.s (exp (-d)*0) := congrFun (ha.charted 0 le_rfl) 1
  refine ⟨w,u,ha.start,?_,?_,hu,?_,?_,?_⟩
  · rw [ha.time le_rfl,mul_zero,hz,zero_add]
  · rw [hh,mul_zero,h.zero]
  · rw [ha.time hu.le,hi]
    exact ⟨lt_add_of_pos_left _ hz₁,by linarith only [hz₂,h₁]⟩
  · rw [ha.work hu.le,hi]
    exact mul_neg_of_pos_of_neg (by positivity) hw
  · obtain ⟨hr₁,_,_,_,ha₁⟩ := ha.scales hu.le
    obtain ⟨hr₀,_,_,_,ha₀⟩ := ha.scales le_rfl
    rw [hr₁,hr₀,ha₀,ha₁,hi,mul_zero,mul_div_mul_left _ _ (exp_pos _).ne']
    exact hr

end
end Tidal.Returns
