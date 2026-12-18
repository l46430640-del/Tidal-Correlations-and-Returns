import Tidal.Assembly.Records
import Tidal.Alert.Exponent
import Tidal.Alert.Current
import Tidal.Alert.Window

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal

namespace Assembly

variable {δ d C σ : ℝ} {u : Flux.Base} {S : Set ℝ}

open Alert (Exact Common)

/-- Same pair of samples for both integer predictions, with known precision
budget M; the timing is allowed to depend on the expansion change. -/
def Accurate (A C d B η x y m M : ℝ) (a : ℕ) :=
  let g := gap x y
  let n := Echo.splitAt x y
  a < min g n ∧ Alert.split Prod.fst x y g ∧ Alert.split Prod.snd x y n ∧
    Exact Prod.fst A C d B η x y m M g a ∧ Exact Prod.snd A C d B η x y m M n a

structure Forecast (N : Assembly δ d C σ u S) (l : S) (B η : ℝ) : Prop where
  known : ∃ H > 0, ∀ J ≥ H, ∀ᶠ ε in 𝓝[N.changes l] 0,
    Accurate (u 0) C (Data.margin d) B η (Selection.record u l)
      (Selection.record u (N.rate l ε)) (m ε) (m ε) ⌈J*log (m ε)⌉₊
  precision : ∀ (a : ℝ → ℕ) (θ : ℝ), θ ∈ Ioo (0:ℝ) 1 →
    Tendsto (fun ε => (a ε:ℝ)/m ε) (𝓝[N.changes l] 0) (𝓝 (θ/h)) →
    ∀ p : ℝ, ∀ᶠ ε in 𝓝[N.changes l] 0,
      let x := Selection.record u l
      let y := Selection.record u (N.rate l ε)
      (1 < θ+p → Accurate (u 0) C (Data.margin d) B η x y (m ε) (p*m ε) (a ε)) ∧
      (θ+p < 1 → Common (u 0) C (Data.margin d) B η x y (p*m ε) (a ε))
  window : ∃ K > 0, ∀ᶠ ε in 𝓝[N.changes l] 0,
    let x := Selection.record u l
    let y := Selection.record u (N.rate l ε)
    ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ Echo.splitAt x y →
      Alert.Window (u 0) C (Data.margin d) B η x y ε K a
  unknown : ∀ β ∈ Ioo (0:ℝ) h, ∃ K > 0, ∃ J, ∀ L ≥ J, ∀ᶠ ε in 𝓝[N.changes l] 0,
    let x := Selection.record u l
    let y := Selection.record u (N.rate l ε)
    Alert.Rounds (u 0) C (Data.margin d) B η β K x y (m ε) L
      (gap x y) (Echo.splitAt x y)

theorem forecast (N : Assembly δ d C σ u S) (l : S) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    N.Forecast l B η := by
  let p := N.model 0 l
  have hd := p.setup.arcs.buffer
  obtain ⟨⟨_,c₁⟩,_,c₂⟩ := Alert.joint p
  refine ⟨?_,?_,Alert.full_window p hη B,fun _ hb => Alert.rounds p B hη hb.1 hb.2⟩
  · obtain ⟨H,hH,h₁⟩ := c₁.one (u 0) C B hd hη
    obtain ⟨K,hK,h₂⟩ := c₂.one (u 0) C B hd hη
    refine ⟨max H K,hH.trans_le (le_max_left ..),fun J hJ => ?_⟩
    obtain ⟨hh,hk⟩ := max_le_iff.mp hJ
    filter_upwards [h₁ J hh,h₂ J hk] with ε he ht
    exact ⟨lt_min he.2.1 ht.2.1,he.1,ht.1,he.2.2,ht.2.2⟩
  intro a θ ht ha r
  filter_upwards [c₁.precision (u 0) C B hd hη ht.1 ht.2 ha r,
    c₂.precision (u 0) C B hd hη ht.1 ht.2 ha r] with ε he hv
  exact ⟨fun h => ⟨lt_min he.2.1 hv.2.1,he.1,hv.1,he.2.2.1 h,hv.2.2.1 h⟩,he.2.2.2⟩

end Assembly

end
end Tidal.Letter
