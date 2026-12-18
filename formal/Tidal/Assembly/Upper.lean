import Tidal.Assembly.Lag
import Tidal.Budget.Physical

open Set Filter Topology Real MeasureTheory
namespace Tidal.Letter.Assembly
noncomputable section
open BianchiIX Entropy Crossover
open Budget (probe reading stride Protocol joint)
open scoped ENNReal

variable {δ d C σ B η ε : ℝ} {u : Flux.Base} {S U : Set ℝ}
  {N : Assembly δ d C σ u S} {w : ℕ → ℕ → ℝ} {l : S}

/-- Spacing r and warning w in whole eras. The protocol uses exactly M
nats of precision at each reading. -/
def Advance (N : Assembly δ d C σ u S) (l : S) (B η ε M : ℝ) (r w : ℕ) :=
  let x := Selection.record u l
  let y := Selection.record u (N.rate l ε)
  let c := r/log (m ε)
  let p := M/log (m ε)
  stride c (m ε) = r ∧ p*log (m ε) = M ∧
    ∃ T, Protocol (u 0) C (Data.margin d) B η x y ε p c T ∧
      probe x (m ε) p c T+w ≤ joint x y ∧
      joint x y < probe x (m ε) p c T+w+stride c (m ε)

def Paced (N : Assembly δ d C σ u S) (l : S) (B η ε : ℝ) (L : ℕ) :=
  ∀ r w : ℕ, 0 < r → r ≤ w → let W := w+(r-1)+L
    (W:ℝ) ≤ log (m ε) → ∀ M ∈ Icc (reading (m ε) W) (m ε), N.Advance l B η ε M r w

/-- One exceptional set controls all affordable warnings, budgets and
spacings simultaneously. Only the allowance L for late bits costs
amplitude measure. -/
def Upper (N : Assembly δ d C σ u S) :=
  ∀ᵐ l ∂volume.restrict S, ∃ hl : l ∈ S, let a : S := ⟨l,hl⟩
    ∀ B, ∀ η > 0, ∀ α > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      volume (Ioo 0 r ∩ {ε | ε ∈ N.changes a ∧ N.Splits a ε ∧ N.Paced a B η ε (k+2)}ᶜ) ≤
        ENNReal.ofReal ((19*(13/20:ℝ)^k+α)*r)

theorem advance (hU : U ⊆ N.changes l) (h : Budget.Piece (Selection.record u l)
    (fun ε => Selection.record u (l.val+ε)) U) (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[U] 0, ∀ L : ℕ,
      (N.positions l ε).1 ≤ (N.positions l ε).2+L → N.Paced l B η ε L := by
  filter_upwards [h.scheduled hU (N.model 0 l) B hη] with ε he L hg r w hr hw W hW M hM
  have hw' : 1 ≤ (W:ℝ) := by exact_mod_cast (show 1 ≤ W by unfold W; omega)
  have hl := zero_lt_one.trans_le (hw'.trans hW)
  have ht : stride (r/log (m ε)) (m ε) = r := by
    rw [stride,div_mul_cancel₀ _ hl.ne',Nat.ceil_natCast]
  have hp := div_mul_cancel₀ M hl.ne'
  refine ⟨ht,hp,he _ (div_pos (by exact_mod_cast hr) hl) w W (ht.le.trans hw) ⟨hw',hW⟩ ?_
    _ (hM.1.trans_eq hp.symm) (hp.trans_le hM.2)⟩
  rw [ht]
  change Crossover.gap (Selection.record u l) (Selection.record u (N.rate l ε)) + w + r ≤
    joint (Selection.record u l) (Selection.record u (N.rate l ε)) + W + 1
  change Crossover.gap (Selection.record u l) (Selection.record u (N.rate l ε)) ≤
    Echo.splitAt (Selection.record u l) (Selection.record u (N.rate l ε))+L at hg
  unfold W Budget.joint
  omega

theorem Aligned.upper (h : N.Aligned w) (hg : N.Lag) (hm : MeasurableSet S)
    (hs : S ⊆ Selection.selected C σ u) (hf : Selection.Family C σ u) : N.Upper := by
  filter_upwards [Budget.pieces hf hs hm,ae_restrict_mem hm] with l hl he
  let a : S := ⟨l,he⟩
  obtain ⟨U,hU,_,hu,hp⟩ := hl _ (h.full a).1 (h.full a).2.2
  refine ⟨he,fun B η hη α hα => ?_⟩
  have hv := eventually_nhdsWithin_iff.mp (advance hU hp B hη)
  obtain ⟨t,ht,hw⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hv.filter_mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,hu.eventually_le_const hα,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with r hr h₀ hd k
  have hr' : 0 < r := hr
  have h₁ : volume (Ioo 0 r ∩ Uᶜ) ≤ ENNReal.ofReal (α*r) := by
    have ht : volume (Ioo 0 r ∩ Uᶜ) ≠ ∞ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_left)
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hr').mp h₀)
  have h₂ := (hg a).2 r hr' k
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (measure_mono ?_).trans ((measure_union_le ..).trans (add_le_add h₂ h₁))
  rintro ε ⟨hi,hx⟩
  by_cases hy : ε ∈ U
  · left
    refine ⟨hi,hU hy,le_of_not_gt fun hn => hx ?_⟩
    exact ⟨hU hy,(hg a).1 ε (hU hy),hw ⟨hi.1,hi.2.trans hd⟩ hy (k+2) (by omega)⟩
  exact .inr ⟨hi,hy⟩

end
end Tidal.Letter.Assembly
