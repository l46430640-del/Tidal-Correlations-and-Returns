import Tidal.Alert.Joint
import Tidal.Cluster.Window
import Tidal.Budget.Buffer
import Tidal.Resolution.Edge

open Set Filter Topology Real MeasureTheory
namespace Tidal.Bell
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Letter
open Budget (joint)
open Cluster (budget)

def price (c b : ℝ) (a : ℕ) :=
  2*log (Resolution.count a)+c*log (log (Resolution.count a))+b

variable {δ d C σ t l : ℝ} {u : Flux.Base} {D : Set ℝ}

def roundAt (u : Flux.Base) (l : ℝ) (D : Set ℝ) (w : ℕ) (ε : ℝ) :=
  joint (Selection.record u l) (phases u l D ε)-w

theorem timing (p : Family δ d C σ l t u D) (w : ℕ) :
    Tendsto (fun ε => Resolution.count (roundAt u l D w ε)/m ε) (𝓝[D] 0) (𝓝 (1/h)) ∧
    ∀ᶠ ε in 𝓝[D] 0, 2*log (m ε) ≤ roundAt u l D w ε := by
  obtain ⟨_,_,hn⟩ := Alert.joint p
  have hm := hn.late
  let x := Selection.record u l
  let Y := phases u l D
  have hg : Tendsto (fun ε => (gap x (Y ε):ℝ)/m ε) (𝓝[D] 0) (𝓝 (1/h)) := by
    refine (p.selection.law.toShared.toTrack.lifetime.div_const h).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with ε he
    unfold horizon
    dsimp only [x,Y]
    field_simp [hpos.ne']
  have he : Tendsto (fun ε => (joint x (Y ε):ℝ)/m ε) (𝓝[D] 0) (𝓝 (1/h)) := by
    have hh := hg.min hn.extent
    rw [min_self] at hh
    refine hh.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with ε hε
    simp only [Budget.joint,Nat.cast_min,min_div_div_right hε.le,x,Y]
  have hv : Tendsto (fun ε => log (m ε)/m ε) (𝓝[D] 0) (𝓝 0) :=
    (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm)
  have hu : ∀ᶠ ε in 𝓝[D] 0, w ≤ joint x (Y ε) ∧
      2*log (m ε) ≤ roundAt u l D w ε := by
    have hh := (hv.const_mul 2).add (hm.const_div_atTop w)
    filter_upwards [hh.eventually_lt he (by simpa using one_div_pos.mpr hpos),
      hm.eventually (eventually_gt_atTop 0),
      (tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop 0)] with ε hi hp hq
    simp only [← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right hp] at hi
    change 0 ≤ log (m ε) at hq
    have hw := Nat.cast_le (α := ℝ) |>.mp (show (w:ℝ) ≤ joint x (Y ε) by linarith)
    refine ⟨hw,?_⟩
    change 2*log (m ε) ≤ ((joint x (Y ε)-w:ℕ):ℝ)
    rw [Nat.cast_sub hw]
    linarith only [hi]
  refine ⟨?_,hu.mono fun _ h => h.2⟩
  have hl := he.add (hm.const_div_atTop (4-w))
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hu] with ε hε
  change _ = (((joint x (Y ε)-w+4:ℕ)):ℝ)/m ε
  rw [Nat.cast_add,Nat.cast_sub hε.1]
  norm_num
  ring

/-- Converting from the amplitude to the observed round costs a
fixed shift in precision, independent of both price parameters. -/
theorem difference (p : Family δ d C σ l t u D) (w : ℕ) (c b : ℝ) :
    Tendsto (fun ε => price c b (roundAt u l D w ε)-budget c b ε)
      (𝓝[D] 0) (𝓝 (2*log (1/h))) := by
  have hm := m_top.mono_left (nhdsWithin_mono 0 p.selection.law.positive)
  let z ε := Resolution.count (roundAt u l D w ε)
  have hz (ε) : 1 < z ε := by unfold z Resolution.count; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (roundAt u l D w ε)]
  have ht : Tendsto (fun ε => log (z ε)-log (m ε)) (𝓝[D] 0) (𝓝 (log (1/h))) := by
    refine ((timing p w).1.log (one_div_pos.mpr hpos).ne').congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with ε he
    exact log_div (zero_lt_one.trans (hz ε)).ne' he.ne'
  have hl := (ht.div_atTop (tendsto_log_atTop.comp hm)).add_const 1
  rw [zero_add] at hl
  have hd := hl.log one_ne_zero
  rw [log_one] at hd
  have he := (ht.const_mul 2).add (hd.const_mul c)
  rw [mul_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 1)] with ε hp
  have hq := (log_pos hp).ne'
  simp only [Function.comp_apply,price,budget,sub_div,div_self hq,sub_add_cancel]
  rw [log_div (log_pos (hz ε)).ne' hq]
  unfold z
  ring

end
end Tidal.Bell
