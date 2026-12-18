import Tidal.Alert.Price
import Tidal.Echo.Resolution
import Tidal.Watch.Balance

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy
open Deviation (bit median)
open Watch.Horizon (Matches)
open Letter (bits)
open Crossover (First)
open Watch (time)
open Crossover (size size_pos size_le log_size_pos same_Q)

variable {ι α : Type} {l : Filter ι} {f : Bool × ℕ → α}
  {x y m : ι → ℝ} {n d : ι → ℕ} {S : Set ℝ}

/-- Both experiments have the same price on a long initial segment.
d is its extent, n is the first actual discrepancy. -/
structure Comparison (l : Filter ι) (S : Set ℝ) (f : Bool × ℕ → α)
    (x y m : ι → ℝ) (n d : ι → ℕ) : Prop where
  regular : Watch.Regular S
  sites : ∀ᶠ i in l, x i ∈ S ∧ y i ∈ S
  late : Tendsto m l atTop
  extent : Tendsto (fun i => (d i:ℝ)/m i) l (𝓝 (1/h))
  rate : ∃ K > 0, ∀ᶠ i in l, ∀ a < d i, Price f (x i) (y i) (m i) K (n i) a

open Echo

theorem lengths {E : Set ℝ} {z : ℝ → ℝ} (hr : Uniform E z) :
    Comparison (fine E) (z '' E) Prod.snd (fun q => z q.1) (fun q => z q.2)
      scale (index z) (index z) := by
  have hs := hr.regular
  refine ⟨hs,.of_forall fun q =>
    ⟨mem_image_of_mem _ q.1.2,mem_image_of_mem _ q.2.2⟩,Echo.late,hr.lifetime,?_⟩
  obtain ⟨B,hB,hb⟩ := hr.resolution
  obtain ⟨L,hL,hl⟩ := hr.comparison
  obtain ⟨C,hC,hc⟩ := hs.guard
  let P := 2*(B+C)
  let K := L+3+P
  have hP : 0 < P := by unfold P; positivity
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [different,hr.logs] with q he hv a ha
  have hx := mem_image_of_mem z q.1.2
  have hy := mem_image_of_mem z q.2.2
  have h₁ := hs.point _ hx
  have h₂ := hs.point _ hy
  have h₃ := hr.distinct q.1.2 q.2.2 he
  have hg := diverge h₁ h₂ h₃
  have hf : split Prod.snd (z q.1) (z q.2) (index z q) :=
    firstLength_spec (fun h => hg.2 (congrFun h _))
  obtain ⟨h₄,h₅⟩ := hl _ q.1.2 _ q.2.2
  have hu : exp (-scale q) = |(q.1:ℝ)-q.2| := by
    rw [scale,neg_neg,exp_log (abs_pos.mpr (sub_ne_zero.mpr he))]
  have h₆ : exp (-scale q-L) ≤ |z q.1-z q.2| := by
    rwa [exp_sub,hu,div_le_iff₀ (exp_pos _),mul_comm]
  have h₇ : |z q.1-z q.2| ≤ exp (-scale q+L) := by rwa [exp_add,hu,mul_comm]
  have hw (w) (hw : w ∈ z '' E) (heq : time (z q.1) (index z q) = time w (index z q)) :
      Covered w (scale q) P (index z q) a := by
    have ht : time (z q.1) (index z q)-scale q ≤ B*log (size (index z q)) :=
      by rw [← neg_sub]; exact neg_le.mp (abs_le.mp (hb _ q.1.2 _ q.2.2 he).1).1
    have hm := (log_le_log (size_pos (index z q))
      (show size (index z q) ≤ size (index z q+1) by unfold size; gcongr; omega)).trans hv.2
    intro u hu
    refine hc w hw _ _ ha.le u (hu.trans (exp_le_exp.mpr ?_))
    rw [← heq]
    unfold P
    linarith only [ht,mul_le_mul_of_nonneg_left hm (add_pos hB hC).le]
  exact price h₁ h₂ h₆ h₇ (by unfold K; linarith) hv.1 hf ha (hg.1.mono ha.le)
    (hw _ hx rfl) (hw _ hy (congrArg (fun a => 2*log a) (same_Q hg.1))) (by unfold K; linarith)

open Crossover (depth gap m_top)

theorem binary {z : ℝ} {Y : ℝ → ℝ} {D : Set ℝ} {L : ℝ}
    (hr : Watch.Shared z Y D) (hL : 0 ≤ L) (ht : ∀ ε ∈ D, Watch.ScalePair z (Y ε) ε L) :
    ∃ S, Comparison (𝓝[D] 0) S Prod.fst (fun _ => z) Y Crossover.m
      (fun ε => gap z (Y ε)) (depth z) := by
  obtain ⟨S,hs,hz,hy⟩ := hr.control
  have hl := nhdsWithin_mono 0 hr.positive
  refine ⟨S,hs,Eventually.mono self_mem_nhdsWithin (fun i hi => ⟨hz,hy i hi⟩),
    m_top.mono_left hl,?_,?_⟩
  · refine ((hr.base.asymptotic.mono_left hl).div_const h).congr fun ε => ?_
    rw [div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hpos.ne']
  obtain ⟨B,hB,hb⟩ := hr.bracket
  refine ⟨L+3+B,by positivity,?_⟩
  obtain ⟨_,_,hn⟩ := hr.locate
  filter_upwards [self_mem_nhdsWithin,hb,hn,hr.base.logs.filter_mono hl]
    with ε he hu hv hw a ha
  have h₁ := ht _ he
  have h₂ := hu a ha.le
  have hx : time z a = time (Y ε) a := by rw [time,time,same_Q h₂.agree]
  have hc (w) (hh : w ∈ ({z,Y ε} : Set ℝ)) (heq : time z a = time w a) :
      Covered w (Crossover.m ε) B (gap z (Y ε)) a := by
    intro u hh'
    apply h₂.stable _ hh
    rwa [Watch.radius,neg_mul,← sub_eq_add_neg,heq]
  exact price (L := L) (B := B) (f := Prod.fst) (hs.point _ hz) (hs.point _ (hy _ he)) h₁.1 h₁.2
    (by linarith) hw.1 hv.2 (ha.trans_le hv.1.1) h₂.agree
    (hc _ (by simp) rfl) (hc _ (by simp) hx) (by linarith)

end
end Tidal.Alert
