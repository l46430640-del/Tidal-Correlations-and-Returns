import Tidal.Sensor.Read
import Tidal.Sensor.Block

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX

variable {ι : Type} {l : Filter ι} {A C d : ℝ} {w : ι → Shot A C d}

theorem scales (hd : 0 < d) (hi : Tendsto (fun i => (w i).i) l atTop) :
    ∀ᶠ i in l, 1 < (w i).area ∧ (w i).T ≤ (w i).area^2 ∧ (w i).area ≤ (w i).T^2 := by
  have hT : Tendsto (fun i => (w i).T) l atTop :=
    tendsto_atTop_mono (fun i => (w i).grows) (tendsto_natCast_atTop_atTop.comp hi)
  obtain ⟨n,hn⟩ := Shot.window (A := A) (C := C) hd
  filter_upwards [hi.eventually (eventually_ge_atTop n),
    hT.eventually (eventually_ge_atTop 4),
    hT.eventually (Selection.log_dominated 5 (256*C))] with i hk ht hh
  have h : |(w i).area - (w i).T| ≤ 128*C*log (w i).T^5 := (hn _ hk).area
  rw [abs_le] at h
  have h₀ : 2 ≤ (w i).area := by linarith
  exact ⟨one_lt_two.trans_le h₀,by nlinarith,by nlinarith⟩

def Decodes {x : ℝ} (b : Logbook A C x) (i n : ℕ) (y : ℝ) :=
  y ∈ Ioo (0:ℝ) 1 ∧ ∀ j ≤ n, Deviation.bit (gaussMap^[j] y) = b.word (i+j) ∧
    Entropy.digit y j = b.length (i+j)

end Sensor

namespace Sensor
open BianchiIX
variable {A C d : ℝ} {w : ℕ → Shot A C d}

theorem close {s : Scale ℕ} (hd : 0 < d) {D : ℝ} (hD : 0 < D) (n : ℕ)
    (hi : Tendsto (fun i => (w i).i) s.u atTop)
    (ep : Epoch s (fun i => (w i).a) (fun i => (w i).j) C)
    {y : ℕ → ℝ} (hr : Read s (fun i => y i-gaussMap^[(w i).i] (w i).x) 0) :
    ∀ᶠ i in s.u, Decodes (w i).b (w i).i n (y i) ∧
      |y i-gaussMap^[(w i).i] (w i).x| ≤ exp (-(D*log (w i).area)) := by
  obtain ⟨X,m⟩ := ep.base
  have ep' : Epoch s (fun i => (w i).b.a) (fun i => (w i).b.j (w i).i) C := ep
  obtain ⟨hx,h₀,h₁⟩ := same (b := fun i => (w i).b) (k := fun i => (w i).i) ep' m
  have hy : Read s y (X.q-1) := by simpa only [zero_add,sub_add_cancel] using hr.add hx
  have ha : Aligned s (fun i => (w i).b) (fun i => (w i).i) y := ⟨ep,X,m,hy⟩
  obtain ⟨L,hL,hl⟩ := small_iff.mp hr
  obtain ⟨_,hT⟩ := ep.time
  have hp := div_pos hL hD
  filter_upwards [hy.positive h₀,hy.lt (Read.one s) h₁,ha.block n,hl,scales hd hi,
    (hT.pow 2).finite _ hp] with i ha hb hg hi hs ht
  refine ⟨⟨⟨ha,hb⟩,hg⟩,hi.trans (exp_le_exp.mpr (neg_le_neg ?_))⟩
  rw [mul_comm D,← le_div_iff₀ hD,log_le_iff_le_exp (zero_lt_one.trans hs.1)]
  rw [div_mul_eq_mul_div] at ht
  exact hs.2.2.trans ((le_abs_self _).trans ht)

end Sensor

namespace Sensor
open BianchiIX

/-- Uniform even if the orbits, launch directions and measured
instants vary with the era. The scalar input may be rounded too. -/
theorem powers (A C : ℝ) {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (n : ℕ) :
    ∃ K > 0, ∃ m : ℕ, ∀ w : Shot A C d, m ≤ w.i →
      w.error ≤ exp (-(K*log w.area)) →
      ∀ y, |y-w.phase| ≤ exp (-(K*log w.area)) →
        |w.phase-gaussMap^[w.i] w.x| ≤ exp (K*log w.area)*w.reference ∧
        Decodes w.b w.i n y ∧ |y-gaussMap^[w.i] w.x| ≤ exp (-(D*log w.area)) := by
  let good (w : Shot A C d) (y K : ℝ) :=
    |w.phase-gaussMap^[w.i] w.x| ≤ exp (K*log w.area)*w.reference ∧
    Decodes w.b w.i n y ∧ |y-gaussMap^[w.i] w.x| ≤ exp (-(D*log w.area))
  by_contra h
  have hx (i : ℕ) : ∃ (w : Shot A C d) (y : ℝ), i ≤ w.i ∧
      w.error ≤ exp (-(8*(i+1)*log w.area)) ∧ |y-w.phase| ≤ exp (-(8*(i+1)*log w.area)) ∧
      ¬good w y (8*(i+1)) := by
    by_contra hx'
    refine h ⟨8*(i+1),by positivity,i,?_⟩
    intro w hi he y hy
    exact by_contra fun hn => hx' ⟨w,y,hi,he,hy,hn⟩
  choose w y hw using hx
  have hi : Tendsto (fun i => (w i).i) atTop atTop :=
    tendsto_atTop_mono (fun i => (hw i).1) tendsto_id
  have hT : Tendsto (fun i => (w i).T) atTop atTop :=
    tendsto_atTop_mono (fun i => (w i).grows) (tendsto_natCast_atTop_atTop.comp hi)
  let f i := (i+1)*log (w i).area
  suffices h : ∃ K > 0, ∀ᶠ i in atTop, |f i| ≤ K*log (w i).T by
    obtain ⟨K,hk,hh⟩ := h
    obtain ⟨i,he,hs,h₀⟩ := (hh.and ((scales hd hi).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*K))))).exists
    have hl := log_le_log (zero_lt_one.trans ((w i).b.chain.time_gt (w i).j)) hs.2.1
    rw [log_pow] at hl
    push_cast at hl
    change log (w i).T ≤ 2 * log (w i).area at hl
    have hp := log_pos hs.1
    exact (mul_lt_mul_of_pos_right (show 2*K < i+1 by linarith) hp).not_ge
      ((le_abs_self _).trans (he.trans (by linarith only [mul_le_mul_of_nonneg_left hl hk.le])))
  apply Cost.logarithmic hT
  intro s hu hb ht
  rcases s.u.em (fun i => |f i| < s.height i) with h'|h'
  · exact h'
  have hl : ∀ᶠ i in s.u, s.height i ≤ f i := by
    filter_upwards [h',(scales hd hi).filter_mono hu] with i h' hs
    have hp := log_pos hs.1
    rw [abs_of_pos (show 0 < f i by unfold f; positivity)] at h'
    exact le_of_not_gt h'
  have hv : ∀ᶠ i in s.u, 8*s.height i ≤ 8*(i+1)*log (w i).area := by
    filter_upwards [hl] with i hh
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  obtain ⟨ep,hm,hp⟩ := capture hd (hi.mono_left hu) hb ht (hv.mono fun i hh =>
    (hw i).2.1.trans (exp_le_exp.mpr (neg_le_neg hh)))
  have hr : Read s (fun i => y i-(w i).phase) 0 :=
    small_iff.mpr ⟨8,by norm_num,hv.mono fun i hh =>
      (hw i).2.2.1.trans (exp_le_exp.mpr (neg_le_neg hh))⟩
  have hx := hr.add hm
  simp only [sub_add_sub_cancel,zero_add] at hx
  have hg := close hd hD n (hi.mono_left hu) ep hx
  obtain ⟨i,he,hg,hl,h₀⟩ := (hp.and (hg.and (hv.and (s.top.eventually (eventually_gt_atTop 0))))).exists
  have ha : 0 ≤ (w i).reference := (exp_pos _).le.trans (le_max_left ..)
  exact ((hw i).2.2.2 ⟨he.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith only [hl,h₀])) ha),hg⟩).elim

end Sensor

end
end Tidal.Letter
