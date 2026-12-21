import Tidal.Paths.Ceiling

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

open Replica
variable {s : Model} {r : Reference} {γ : Route} {u v E : ℝ} {J : Set ℝ}

variable {y z : ℝ} {g : ℝ → ℝ}

def AtMost (E : Set ℝ) (D : ℝ → ℝ) (d : ℝ) :=
  ∀ᶠ t₀ in atTop, ∀ b > d,
    ∀ᶠ t in atTop, ((E ∩ Ico t₀ t).ncard:ℝ)/D t < b

theorem slower {E : Set ℝ} (h : Latitude.Frequency E f d)
    (h₀ : ∀ᶠ t in atTop, 0 < f t) (hc : ∀ᶠ t in atTop, f t ≤ g t) :
    AtMost E g d := by
  filter_upwards [h] with t₀ ht b hb
  filter_upwards [h₀,hc,ht.eventually (gt_mem_nhds hb)] with t hi hh hu
  exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hi hh) hu

theorem proper_order (hk : 0 < k) (hc : 0 < c)
    (hx : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ t in atTop, 0 < g t)
    (hu : ∀ᶠ t in atTop, g t ≤ k*f t) :
    ∀ᶠ t in atTop, 0 < Records.proper f (c/k) t ∧
      Records.proper f (c/k) t ≤ Records.proper g c t := by
  filter_upwards [hg,hu,hx.eventually (gt_mem_nhds (show (0:ℝ) < c/k/exp 1 by positivity))]
    with t hp hh hf
  have h₁ := pos_of_mul_pos_right (hp.trans_le hh) hk.le
  have h₂ : 1 < log (c/k/f t) := by
    rw [lt_log_iff_exp_lt (by positivity),lt_div_iff₀ h₁,mul_comm]
    exact (lt_div_iff₀ (exp_pos _)).mp hf
  refine ⟨log_pos h₂,log_le_log (zero_lt_one.trans h₂) (log_le_log (by positivity) ?_)⟩
  rw [show c/k/f t = c/(k*f t) by ring]
  exact div_le_div_of_nonneg_left hc.le hp hh

theorem Route.Runs.upper (h : γ.Runs s a) (hh : StrictMonoOn (γ.length s a) (Ici a))
    (hc : Cylinder s r E J) (hs : Generic.Survey r.o C) (hj : IsCompact J)
    (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0) (hv : ∀ᶠ i in atTop, γ.x i ∈ J)
    (hw : 0 < c) (hu : 1 ≤ u) (huv : u ≤ v) {B : Set ℝ}
    (hB : Ioo u v ⊆ B) (hB' : B ⊆ Icc u v) :
    AtMost (Transits.samples (Records.passages s (γ.label a))
      (Records.parameter s (γ.label a)) B)
      (Records.proper (γ.remaining s a) c) (6*(log v-log u)/π^2) := by
  obtain ⟨i,hi⟩ := hv.exists
  have hx := hc.normal hi
  have hk := div_pos two_pos (abs_pos.mpr (ho _ hi))
  have hl := proper_order hk hw hx.clock_end (h.endpoints hh).2
    (h.ceiling hh hc hi (ho _ hi) hv)
  have hf := h.copies hc hv
  obtain ⟨_,hp⟩ := h.path hf hj ho hv
  exact slower ((Records.timed hs hp hf hf.pair (Records.normal_scale hx hs)).clock
    _ (div_pos hw hk) _ _ hu huv _ hB hB') (hl.mono fun _ ht => ht.1)
    (hl.mono fun _ ht => ht.2)

end
end Tidal.Paths
