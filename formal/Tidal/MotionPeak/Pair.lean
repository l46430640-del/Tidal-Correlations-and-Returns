import Tidal.MotionPeak.Delay

open Set Filter Topology Metric MeasureTheory
namespace Tidal.MotionPeak
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Residue
open scoped Classical

variable {o : Orbit} {γ : ℝ → ℝ} {u : ℝ → Velocity} {a : Train} {i : ℕ}
    {t v d C δ θ : ℝ}

variable {β r l : ℝ}

theorem normal (hs : Safe a i C δ 96) (hd : δ ≤ |sin l|) :
    Walk a i C δ 96 (fun _ => l) (fun _ => 0) :=
  ⟨hs,fun _ _ => hd,fun _ _ => by simpa using! hasDerivAt_const _ l,
    fun _ _ => by norm_num,fun _ _ => ⟨0,hasDerivAt_const ..,by norm_num⟩⟩

theorem pair (ha : Controlled a C) (hd : 0 < δ) (hb : β < 1) :
    ∀ᶠ i in atTop, ∀ t θ v, Summit a i C t θ v → δ ≤ |sin θ| →
      ∀ l, δ ≤ |sin l| → |θ-l| ≤ allowance C (a.o.T t) →
        ∀ r, Passage.Peak a i r l →
        |a.o.T t-a.o.T r| ≤ |t-r| ∧ |t-r| ≤ exp (-(β*a.T i)) := by
  obtain ⟨η,hη,hη',h⟩ := shrink hd hb
  obtain ⟨L,hL⟩ := bounded_delay C hη hη'
  filter_upwards [a.diverges.eventually h,(a.diverges.comp (tendsto_sub_atTop_nat 1)).eventually
    (eventually_ge_atTop L),late ha 96 hd,accurate ha hη'] with i hx hl hs he t θ v hu hθ l hl' hh r hr
  have hw := normal hs hl'
  have hm := hw.interior hr.arc ((Passage.summit hr hr.arc).mpr rfl)
  have hc := clocks hu.toWindow hr.arc hm
  have hz := (he t θ v hu).2.1
  have h₁ := hh.trans (hL a i hl t hu.toWindow)
  have h₂ := compare_s (half_pos hd) (margin hθ (h₁.trans hx.2.1)) (hz.trans hx.1) hr.middle
  refine ⟨hc.1,hc.2.trans (le_trans ?_ hx.2.2)⟩
  apply mul_le_mul_of_nonneg_left (h₂.trans ?_) (by positivity)
  rw [abs_sub_comm l θ]
  gcongr
  exact hz

theorem correspond (ha : Controlled a C) (hd : 0 < δ) (hb : β < 1) :
    ∀ᶠ i in atTop, ∀ γ u, Geodesic a.o γ u → (∀ t ∈ arc a i, δ ≤ |sin (γ t)|) →
      ∀ l, δ ≤ |sin l| → Tendsto γ atTop (𝓝 l) →
        let r := Summits.sample a l i
        (∀ t ∈ arc a i, (IsLocalMax (length a.o γ) t ↔ t = peak a γ i) ∧
          (IsLocalMax (fun y => U a.o y l) t ↔ t = r)) ∧
        |a.o.T (peak a γ i)-a.o.T r| ≤ |peak a γ i-r| ∧ |peak a γ i-r| ≤ exp (-(β*a.T i)) := by
  filter_upwards [pair ha hd hb,late ha 96 hd,Passage.uniformly a hd] with i hi hs he γ u g hγ l hl hg
  have hw := fall hs hγ g
  have hp : Passage.Peak a i (Summits.sample a l i) l := by
    rw [Summits.sample,if_pos (he l hl)]
    exact he l hl
  obtain ⟨x,hx,ht⟩ := travel ha.tail g.zero.le (fun _ hy => angular g hy)
  have eq := tendsto_nhds_unique hx hg
  subst x
  exact ⟨fun _ hh => ⟨hw.single hh,Passage.summit hp hh⟩,hi _ _ _ hw.summit
    (hγ _ (inside ..)) l hl (ht _ (g.zero.ge.trans (active (inside ..)))).1 _ hp⟩

end
end Tidal.MotionPeak
