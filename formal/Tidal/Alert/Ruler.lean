import Tidal.Alert.Lead
import Tidal.Alert.Window

open Set Filter Topology Real
namespace Tidal.Alert
noncomputable section
open BianchiIX Entropy Crossover Letter
open Watch (time)
open Echo (splitAt)

variable {A C d B η x y ε K : ℝ}

/-- Two clocks and a calibrated set of samples, all on the same trial. -/
structure Ruler (A C d B η x y ε K : ℝ) : Prop where
  bits : Clock x (m ε) K (gap x y)
  digits : Clock x (m ε) K (splitAt x y)
  agree : Deviation.Agree (splitAt x y) x y
  readings : ∃ H ≤ K, ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ splitAt x y →
    Window A C d B η x y ε H a

variable {δ σ l c : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem ruler (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∃ K ≥ 1, ∀ᶠ ε in 𝓝[D] 0,
      Ruler (u 0) C (Data.margin d) B η (Selection.record u l) (phases u l D ε) ε K := by
  let x := Selection.record u l
  have h := p.selection.law
  obtain ⟨S,hr,hx,hy⟩ := h.toShared.control
  obtain ⟨L,hL,hl⟩ := p.scales
  obtain ⟨G,hG,hg⟩ := h.toShared.first_time
  obtain ⟨J,hJ,hj⟩ := hr.increment
  obtain ⟨H,hH,hw⟩ := full_window p hη B
  let K := G+J+L+H+20
  have hk : 1 ≤ K := by unfold K; linarith
  have hc : Watch.Calm K x := fun a n => (hj _ hx a n).trans
    (mul_le_mul_of_nonneg_right (by unfold K; linarith)
      (add_nonneg (Nat.cast_nonneg _) (log_size_pos _).le))
  have hs := nhdsWithin_mono 0 h.positive
  refine ⟨K,hk,?_⟩
  filter_upwards [self_mem_nhdsWithin,hw,hg,h.size_first,h.common,
    h.base.logs.filter_mono hs,h.base.scale.filter_mono hs,
    (m_top.mono_left hs).eventually (eventually_ge_atTop (L+5))]
    with ε he hw ht hb ha hm hh hp
  let y := phases u l D ε
  have ax := hr.point _ hx
  have ay := hr.point _ (hy ε he)
  have hn := sub_ne_zero.mp (abs_pos.mp ((exp_pos _).trans_le (hl ε he).1))
  have hd := Echo.diverge ax ay hn
  have hv := digit_clock ax ay hn (hl ε he) hp
  have hm' := zero_le_one.trans hm.1
  refine ⟨⟨hk,hm.1,hc,(ht x (by simp [x])).trans
    (mul_le_mul_of_nonneg_right (by unfold K; linarith) hm'),hb⟩,
    ⟨hk,hm.1,hc,?_,hv.2⟩,hd.1,H,by unfold K; linarith,hw⟩
  have hk' : depth x ε ≤ splitAt x y := by
    by_contra! hlt
    exact hd.2 (by rw [← ax.nat_digit,← ay.nat_digit,ha.1 _ hlt])
  have hu : time x (depth x ε) ≤ time x (splitAt x y) :=
    mul_le_mul_of_nonneg_left (log_le_log (Q_pos _ _) (Q_mono x hk')) two_pos.le
  have ht : m ε ≤ time x (depth x ε)+10*log (size (depth x ε)) := hh.clock.2
  rw [abs_le]
  have h₁ := mul_le_mul_of_nonneg_right (show 20 ≤ K by unfold K; linarith) hm'
  have h₂ := mul_le_mul_of_nonneg_right (show L ≤ K by unfold K; linarith) hm'
  exact ⟨by linarith only [ht,hm.2,hu,h₁],
    by linarith only [hv.1,le_mul_of_one_le_right hL hm.1,h₂]⟩

end
end Tidal.Alert
