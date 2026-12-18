import Tidal.Fresh.Profile
import Tidal.Streak.Reports

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Subsequence (Fits fits_indices)
open Letter
variable {u v : ℕ → Bool} {n k p g w b : ℕ} {f h : ℕ → ℕ} {B δ C : ℝ}

theorem Balance.first (ha : Balance (endOf u n) (endOf v n) δ B C) (hd : δ ≤ 1/4) :
    First (fun i => u i ≠ v i) (Scan.initial u v) := by
  have he : ∃ i, u i ≠ v i := by
    by_contra! h
    obtain ⟨m,hm⟩ := exists_nat_gt (4*B)
    exact hm.not_ge (ha.lag (p := m) hd fun _ _ => h _)
  have ht : First (fun i => u i ≠ v i) (Nat.find he) :=
    ⟨Nat.find_spec he,fun _ => Nat.find_min he⟩
  rwa [Scan.initial,first_eq ht]

variable {D E : Set ℝ} {F : ℝ → ℝ} {l : ℝ}

def Law (D : Set ℝ) (x : ℝ) (Y : ℝ → ℝ) (s : ℕ → ℕ) :=
  ∀ d > 0, ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0,
    let n := splitAt x (Y ε)
    Transition (bits x) (bits (Y ε)) (gap x (Y ε)) n (alarm x ε) (s n) η d

theorem local_law (h : Echo.Uniform E F) (he : MeasurableSet E) (hf : Measurable F)
    (hl : l ∈ E) (hx : Base (F l)) (hm : MeasurableSet D) (hd : RightFull D) (hp : D ⊆ Ioi 0)
    (ht : ∀ ε ∈ D, l+ε ∈ E) (hy : ∀ ε ∈ D, Base (F (l+ε)))
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧ Law U (F l) (fun ε => F (l+ε)) s := by
  obtain ⟨U,hU,h₁,h₂,h₃⟩ := tail h he hf hl hm hd hp ht hs
  obtain ⟨L,hL,hc⟩ := Streak.comparison h
  have hh := (next_top h hl hp ht).mono_left (nhdsWithin_mono 0 hU)
  have hb := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (hs.comp hh)
  refine ⟨U,hU,h₁,h₂,fun d hd' => ?_⟩
  let δ := min (d/8) (1/4)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := min_le_right ..
  have he' : 8*δ ≤ d := by linarith only [show δ ≤ d/8 from min_le_left ..]
  obtain ⟨C,hC,hw⟩ := h₃ _ hδ
  refine ⟨δ/(C+1),by positivity,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin,(hb.const_mul_atTop hδ).eventually
    (eventually_ge_atTop (Streak.slack L+8))] with ε hv hε hb'
  have hn := hc _ hl ε (hp (hU hε)) (ht _ (hU hε))
  have hg := (calm_start hv hδ.le hC.le).first hδ'
  exact transition hv hg (Streak.run hx (hy ε (hU hε)) hn.spec.1 hg.1)
    hδ hδ' he' hC.le hn.locate hb'

end
end Tidal.Fresh
