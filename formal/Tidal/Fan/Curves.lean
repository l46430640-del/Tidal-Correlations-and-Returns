import Tidal.Fan.Width
import Tidal.Fan.Choices
import Tidal.Fresh.Signals

open Set Filter Topology Real
namespace Tidal.Fan
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near Sign side)

open Letter
open Letter
variable {g w b p n : ℕ} {θ δ η ε : ℝ} {u v : ℕ → Bool}

structure Curve (u v : ℕ → Bool) (g b : ℕ) (θ η δ : ℝ) : Prop where
  first : First (fun i => u i ≠ v i) g
  raw : ∀ w ≥ b,
    |Scan.fraction (Fresh.endOf u g) (Fresh.endOf v g) w - (1+profile g θ w)/2| ≤ δ
  best : ∀ w ≥ b, ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ η*w →
    |Scan.best (Fresh.endOf u g) (Fresh.endOf v g) w d - (1-profile g θ w)/2| ≤ δ

theorem curve {a : ℕ} (h : Fresh.Transition u v g n a b η (δ/2))
    (hb : ∀ w ≥ b, |Fresh.width (n-g) w-profile g θ w| ≤ δ) :
    Curve u v g b θ η δ := by
  refine ⟨h.first,fun w hw => ?_,fun w hw d hd hd' => ?_⟩
  · have hu := (h.bit w hw).raw
    have hv := hb w hw
    unfold Fresh.high at hu
    rw [abs_le] at hu hv ⊢
    constructor <;> linarith only [hu,hv]
  have hu := (h.bit w hw).best d hd hd'
  have hv := hb w hw
  unfold Fresh.low at hu
  rw [abs_le] at hu hv ⊢
  constructor <;> linarith only [hu,hv]

theorem curve_lower {a : ℕ} (h : Fresh.Transition u v g n a b η (δ/2))
    (hb : 0 < b) (hw : 1/(b:ℝ) ≤ δ)
    (hθ : θ ∈ Icc (0:ℝ) 1) (hp : n = g+⌊θ*scale g⌋₊) :
    Curve u v g b θ η δ := by
  apply curve h
  rw [hp,Nat.add_sub_cancel_left]
  intro w h
  exact (floor g w (hb.trans_le h) θ hθ.1).trans
    ((one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr h)).trans hw)

variable {u : ℕ → Bool} {r : ℕ → ℕ} {q : ℕ → ℝ}
variable {E D : Set ℝ} {l : ℝ} {f : ℝ → ℝ} {s : ℝ → ℕ}
variable {b : ℕ → ℕ}
variable {V : E → ℕ → Bool} {T : E → ℕ → ℕ}

def Limit (E : Set ℝ) (l : ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (V : E → ℕ → Bool) (T : E → ℕ → ℕ) :=
  ∀ δ > 0, ∀ᶠ ε in 𝓝[Streak.steps E l] 0, ∀ h : l+ε ∈ E,
    let z : E := ⟨_,h⟩
    ∀ g : ℕ, First (fun i => u i ≠ V z i) g →
      ((Echo.firstLength r (T z) - g : ℕ) : ℝ) ≤ (1+δ)*scale g

theorem limit (h : Echo.Uniform E f) (hl : l ∈ E) (ht : Streak.Sharp E f l) :
    Limit E l (bits (f l)) (digit (f l)) (fun z => bits (f z)) (fun z => digit (f z)) := by
  intro δ hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((upper hd).and (ht.upper 2 (by norm_num) 0))
  have hm := Resolution.shared_top (D := Streak.steps E l) h hl
    (fun _ hε => hε.1) (fun _ hε => hε.2)
  filter_upwards [self_mem_nhdsWithin,hm.eventually (eventually_ge_atTop N)] with ε hε hn hy
  dsimp only
  intro g hg
  have hb : bits (f l) g ≠ bits (f (l+ε)) g := hg.1
  obtain ⟨h₁,h₂⟩ := hN g (hn.trans (Streak.shared_le hb))
  exact h₁ _ (h₂ ε hε.1 hy hb).2.1

def Compatible (E : Set ℝ) (l : ℝ) (u : ℕ → Bool) (V : E → ℕ → Bool)
    (b : ℕ → ℕ) (s : ℝ → ℕ) :=
  ∀ ε > 0, ∀ h : l+ε ∈ E, ∀ g : ℕ, First (fun i => u i ≠ V ⟨_,h⟩ i) g → b g = s ε

def AllCurves (E D : Set ℝ) (l : ℝ) (b : ℕ → ℕ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (V : E → ℕ → Bool) (T : E → ℕ → ℕ) :=
  ∀ δ > 0, ∃ η > 0,
    (∀ᶠ ε in 𝓝[D] 0, ∀ h : l+ε ∈ E, ∃ θ ∈ Icc (0:ℝ) 1,
      let v := V ⟨_,h⟩
      Curve u v (Scan.initial u v) (b (Scan.initial u v)) θ η δ) ∧
    ∀ H ⊆ D, RightFull H → ∀ ρ > 0, ∃ᶠ g in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
      ∃ ε ∈ H, ε ∈ Ioo (0:ℝ) ρ ∧ ∃ h : l+ε ∈ E,
        let z : E := ⟨_,h⟩
        Delay u (V z) r (T z) g (g+⌊θ*scale g⌋₊) ∧ Curve u (V z) g (b g) θ η δ

/-- Every curve is approximated at arbitrarily late common values of
the first unequal bit, simultaneously at every allowed width. -/
theorem all_curves (hl : Limit E l u r V T) (hc : Choices E l u r V T)
    (hd : D ⊆ Streak.steps E l) (hs : Tendsto s (𝓝[>] 0) atTop)
    (hbs : Compatible E l u V b s) (hw : Fresh.Windows E D l s q u r V T) :
    AllCurves E D l b u r V T := by
  intro δ hδ
  obtain ⟨η,hη,ha⟩ := hw (δ/2) (half_pos hδ)
  have ht := hs.mono_left (nhdsWithin_mono 0 (show D ⊆ Ioi 0 from fun _ h => (hd h).1))
  have hu := ht.eventually (eventually_gt_atTop 0)
  have hv := ((tendsto_natCast_atTop_atTop.comp ht).const_div_atTop (1:ℝ)).eventually_le_const hδ
  refine ⟨η,hη,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,ha,hu,(hl δ hδ).filter_mono (nhdsWithin_mono 0 hd)] with ε hm he hp ht hy
    obtain ⟨θ,hθ,hb⟩ := ceiling hδ (ht hy _ (he hy).first)
    refine ⟨θ,hθ,?_⟩
    dsimp only
    have hε := (hd hm).1
    rw [hbs ε hε hy _ (he hy).first]
    exact curve (he hy) (fun _ h => hb _ (hp.trans_le h))
  intro H hH hH' ρ hρ
  obtain ⟨d,hp,hq⟩ := Metric.mem_nhdsWithin_iff.mp ((ha.and hu).and hv)
  apply (hc H hH' 0 (min ρ d) (lt_min hρ hp)).mono
  intro g hg θ hθ
  obtain ⟨ε,hε,he,hy,hb⟩ := hg _ (affordable g hθ)
  have he' := hq (show ε ∈ Metric.ball (0:ℝ) d ∩ D from
    ⟨by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he.1]
        exact (lt_min_iff.mp he.2).2,hH hε⟩)
  obtain ⟨⟨hw',hs'⟩,hu'⟩ := he'
  refine ⟨ε,hε,⟨he.1,(lt_min_iff.mp he.2).1⟩,hy,hb,?_⟩
  have h₁ : Scan.initial u (V ⟨_,hy⟩) = g := first_eq hb.bit
  have h₂ : Echo.firstLength r (T ⟨_,hy⟩) = g+⌊θ*scale g⌋₊ := first_eq hb.digit
  have hh := hw' hy
  dsimp only at hh ⊢
  rw [h₁] at hh
  rw [hbs ε he.1 hy g hb.bit]
  exact curve_lower hh hs' hu' hθ h₂

theorem compatible (h : Echo.Uniform E f) (hl : l ∈ E) (hb : Tendsto b atTop atTop) :
    ∃ s : Fresh.Minimum,
      Compatible E l (bits (f l)) (fun z => bits (f z)) b s.val := by
  let k (ε : ℝ) := if l+ε ∈ E then
      max (gap (f l) (f (l+ε))) (Resolution.shared (f l) (f (l+ε))) else ⌈m ε⌉₊
  have ht : Tendsto k (𝓝[>] 0) atTop := by
    have hh := Resolution.shared_top (D := Streak.steps E l) h hl
      (fun _ hε => hε.1) (fun _ hε => hε.2)
    refine tendsto_atTop.mpr fun N => ?_
    have hn := eventually_nhdsWithin_iff.mp (hh.eventually (eventually_ge_atTop N))
    filter_upwards [self_mem_nhdsWithin,hn.filter_mono nhdsWithin_le_nhds,
      (tendsto_nat_ceil_atTop.comp m_top).eventually (eventually_ge_atTop N)]
      with ε hε h' hm
    unfold k
    split
    next hy => exact (h' ⟨hε,hy⟩).trans (le_max_right ..)
    exact hm
  refine ⟨⟨b ∘ k,hb.comp ht⟩,fun ε _ hy g hg => ?_⟩
  have he : gap (f l) (f (l+ε)) = g := first_eq hg
  have hr : Resolution.shared (f l) (f (l+ε)) ≤ g :=
    Streak.shared_le (x := f l) (y := f (l+ε)) hg.1
  simp only [Function.comp_apply,k,if_pos hy,he,max_eq_left hr]

end
end Tidal.Fan
