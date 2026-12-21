import Tidal.Records.Laws

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

def Causal (s : Model) (γ : ℝ → ℝ) :=
  ∀ᶠ T in atTop, ∃ v, HasDerivAt γ v T ∧ |v| ≤ AreaWave.a s.g.v (T,γ T)

theorem path (hc : Copies s r γ) (hv : Causal s γ) (hd : 0 < δ)
    (ha : ∀ᶠ T in atTop, δ ≤ |sin (r.angle (γ T))|) :
    Transits.Path r.o (r.line γ) δ := by
  refine Transits.path hd (r.late.eventually ha) ?_
  filter_upwards [hc,r.late.eventually hv] with t ht hv'
  obtain ⟨v,h₁,h₂⟩ := hv'
  exact ht.angular_speed h₁ h₂

theorem arrived (hc : Copies s r γ) (hv : Causal s γ) (hy : Tendsto γ atTop (𝓝 y))
    (ha : sin (r.angle y) ≠ 0) : ∃ δ, Transits.Path r.o (r.line γ) δ := by
  have hp := half_pos (abs_pos.mpr ha)
  refine ⟨_,path hc hv hp ?_⟩
  exact (((Real.continuous_sin.comp r.continuous).abs.tendsto y).comp hy).eventually
    (le_mem_nhds (half_lt_self (abs_pos.mpr ha)))

theorem margin (hj : IsCompact J) (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0)
    (hm : ∀ᶠ T in atTop, γ T ∈ J) : ∃ δ > 0, ∀ᶠ T in atTop, δ ≤ |sin (r.angle (γ T))| := by
  obtain ⟨T,hT⟩ := hm.exists
  obtain ⟨y,hy,hh⟩ := hj.exists_isMinOn ⟨γ T,hT⟩ (Real.continuous_sin.comp r.continuous).abs.continuousOn
  exact ⟨_,abs_pos.mpr (ho y hy),hm.mono fun _ ht => hh ht⟩

def Arc (s : Model) (J : Set ℝ) :=
  (∀ x ∈ J, Returns s x) ∧
  ∀ γ, Causal s γ → (∀ᶠ T in atTop, γ T ∈ J) →
    Laws s γ .curvature ∧ Sampling s γ

theorem arc (h : Cylinder s r E J) (hs : Survey r.o C) (hj : IsCompact J)
    (ho : ∀ y ∈ J, sin (r.angle y) ≠ 0) : Arc s J := by
  refine ⟨fun _ hx => normal hs (ho _ hx) (h.normal hx),?_⟩
  intro γ hv hm
  have hc : Copies s r γ := by
    filter_upwards [eventually_ge_atTop r.o.a,r.late.eventually (eventually_gt_atTop E),
      r.late.eventually hm] with t ht he hx
    have hh := h (r.site t (γ (r.clock t))) he hx
    change Copy s r (r.time (r.clock t)) (γ (r.clock t)) at hh
    rwa [Reference.left ht] at hh
  obtain ⟨δ,hd,ha⟩ := margin hj ho hm
  have hp := path hc hv hd ha
  exact ⟨laws hs hp hc (m := .curvature) hc.pair,sampling hs hp hc⟩

theorem split (h : Insertion.Split s.P a d W G s.g) : Arc s (Insertion.large s.P d) ∧
    ∃ E ≥ a, Rigidity.Rank (strip E (Ioo (2*d) (s.P-2*d)))
      (fun p => (s.scalar p).re) (fun p => (s.scalar p).im) := by
  obtain ⟨r,C,hr⟩ := typical h.reference
  obtain ⟨E,_,hg,_⟩ := h.protects
  exact ⟨arc (hr.represents.protected hg) hr.survey isCompact_Icc
    (fun _ hx => hr.off _ (h.arcs.2.2.2.1 hx)),split_rank h⟩

end
end Tidal.Records
