import Tidal.Passage.Slope
import Tidal.Passage.Level

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def gain (o : Orbit) (θ t : ℝ) := gate (o.h t) (o.p t) (tilt (o.s t) θ)
def action (o : Orbit) (θ t : ℝ) := o.e t * spin (o.s t) θ^2 / gain o θ t
def impulse (a : Train) (i : ℕ) (θ : ℝ) :=
  ∫ t in incoming a i..outgoing a i, action a.o θ t

def level (a : Train) (i : ℕ) (θ t : ℝ) := dir a i * tilt (a.o.s t) θ
def potential (a : Train) (i : ℕ) (x : ℝ) := -log (gate (a.H i) (a.v i) x)
def frozen (a : Train) (i : ℕ) (θ t : ℝ) := potential a i (level a i θ t)

theorem gain_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < gain o θ t := by
  have he := le_abs_self (o.p t*tilt (o.s t) θ)
  rw [abs_mul] at he
  unfold gain gate
  linarith only [he,mul_le_of_le_one_right (abs_nonneg (o.p t)) (tilt_le (o.s t) θ),
    o.p_lt ht,o.hpos ht]

theorem action_cont (ht : o.a ≤ t) (θ : ℝ) : ContinuousAt (action o θ) t := by
  have hc := o.flow t ht
  have he := (o.de ht).continuousAt
  have hv := hc.hp.continuousAt
  have hh := (o.dh ht).continuousAt
  have hz := (dspin hc.hs (hasDerivAt_const t θ)).continuousAt
  have hg := (dtilt hc.hs (hasDerivAt_const t θ)).continuousAt
  exact (he.mul (hz.pow 2)).div ((hh.const_mul 2).sub (hv.mul hg)) (gain_pos ht θ).ne'

theorem level_bound (a : Train) (i : ℕ) (θ t : ℝ) : |level a i θ t| ≤ 1 := by
  rw [level,abs_dir]; exact tilt_le ..

theorem potential_pos (a : Train) (i : ℕ) (hx : |x| ≤ 1) : a.H i ≤ gate (a.H i) (a.v i) x := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (a.vpos i).le
  unfold gate
  linarith only [hm,a.vlt i]

theorem control (a : Train) (i : ℕ) (hx : |x| ≤ 1) :
    HasDerivAt (potential a i) (a.v i / gate (a.H i) (a.v i) x) x := by
  have hh := (a.vpos i).trans (a.vlt i)
  have hm := hh.trans_le (potential_pos a i hx)
  convert! ((((hasDerivAt_id' x).const_mul (a.v i)).const_sub (2*a.H i)).log hm.ne').neg using 1
  simp [gate,neg_div]

namespace Site
variable (h : Site a i t)
include h

theorem dlevel (θ : ℝ) :
    HasDerivAt (level a i θ) (|a.o.p t| * spin (a.o.s t) θ^2) t := by
  have he := (dtilt (a.o.flow _ h.active).hs (hasDerivAt_const t θ)).const_mul (dir a i)
  simpa only [zero_mul,zero_div,add_zero,← mul_assoc,h.sign] using! he

theorem dgain (θ : ℝ) :
    gain a.o θ t = gate (a.o.h t) |a.o.p t| (level a i θ t) := by
  rw [gain,gate,gate,level,← h.sign]
  rcases (orientation a i).1 with he|he <;> simp [he]

theorem tolerance (θ : ℝ) :
    let b := |a.o.p t| * spin (a.o.s t) θ^2
    let d := a.v i / gate (a.H i) (a.v i) (level a i θ t) * b
    HasDerivAt (frozen a i θ) d t ∧ |action a.o θ t-d| ≤ 8*err a i*b := by
  have hp := abs_pos.mpr h.nz
  let b := |a.o.p t| * spin (a.o.s t) θ^2
  refine ⟨(control a i (level_bound a i θ t)).comp t (h.dlevel θ),?_⟩
  have he : action a.o θ t =
      a.o.e t/|a.o.p t|/gate (a.o.h t) |a.o.p t| (level a i θ t)*b := by
    rw [action,h.dgain]
    unfold b
    rw [div_right_comm,← mul_assoc,div_mul_cancel₀ _ hp.ne',div_mul_eq_mul_div]
  change |action a.o θ t-_ * b| ≤ _
  rw [he,← sub_mul,abs_mul,abs_of_nonneg (by unfold b; positivity : 0 ≤ b)]
  exact mul_le_mul_of_nonneg_right (h.accuracy (level_bound ..)) (by unfold b; positivity)

end Site

end
end Tidal.Passage
