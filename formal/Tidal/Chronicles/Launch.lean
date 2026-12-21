import Tidal.Chronicles.Frequency

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Chronicles
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open Generic Transits
open scoped Classical
variable {o w : Orbit} {a : Train} {C x t d δ u v θ τ : ℝ} {J : ℕ → ℕ}
  {γ ψ F D : ℝ → ℝ} {V : ℝ → Particle.Velocity} {E B : Set ℝ} {R : ℕ → ℝ}

theorem from_time (h : Survey o C) (ht : 0 ≤ t) : ∃ w, Later o w t := by
  obtain ⟨w,hw,he⟩ := Flux.exists_orbit (Flux.active_chart h.zero ht)
  exact ⟨w,h.zero,hw,ht,by rw [Flux.path h.zero rfl ht,he]⟩

theorem survey (h : Survey o C) (e : Later o w d) : Survey w C := by
  refine ⟨e.start,fun L => ?_⟩
  obtain ⟨s,p,σ,l,hs,hp,g⟩ := h.returns (max L (max 1 L + d))
  obtain ⟨_,hh⟩ := max_le_iff.mp hs
  have h1 := (le_sub_iff_add_le.mpr hh)
  have h2 := max_le_iff.mp h1
  exact ⟨s-d,p,σ,l,h2.2,(max_le_iff.mp hp).1,h2.1,by
    rw [e.origin,← Flux.flow_add _ (zero_le_one.trans h2.1) e.time,sub_add_cancel,g.same],
    g.family,g.member,g.law⟩

theorem horizon (h : Survey o C) :
    ∃ L, Tendsto (Sheets.epoch o) atTop (𝓝 L) := by
  obtain ⟨d,_,a,_,_,e⟩ := origin h 0
  refine ⟨Causal.horizon a.o (a.o.T a.o.a)-Sheets.epoch a.o 0+Sheets.epoch o (0+d),?_⟩
  apply Generic.unshift (t := d)
  apply (((Transits.radius e.control.tail).sub_const (Sheets.epoch a.o 0)).add_const
    (Sheets.epoch o (0+d))).congr'
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [optical e.later le_rfl hs,sub_add_cancel]
  rfl

/-- A late launch bound uniform over the whole mass shell. -/
theorem protection (h : Survey o C) (hd : 0 < δ) :
    ∀ᶠ t in atTop, ∀ w, Later o w t → ∀ γ V, Particle.Geodesic w γ V →
      2*δ ≤ |sin (γ 0)| → ∀ s ≥ 0, δ ≤ |sin (γ s)| := by
  obtain ⟨L,hL⟩ := horizon h
  obtain ⟨u,hu⟩ := eventually_atTop.mp (hL.eventually
    (Metric.ball_mem_nhds L (half_pos hd)))
  filter_upwards [eventually_ge_atTop u] with t ht w hw γ V hg hθ s hs
  have he : |γ s-γ 0| ≤ Sheets.epoch w s - Sheets.epoch w 0 := by
    rw [abs_sub_comm,← neg_sub_neg (Sheets.epoch w 0) (Sheets.epoch w s)]
    apply Liouville.variation (g := fun s => -Sheets.epoch w s) hs
    intro v hv
    obtain ⟨_,hx,hv'⟩ := speed hg hv.1
    exact ⟨_,_,hx,(Sheets.depoch (hg.zero.le.trans hv.1)).neg,by simpa using hv'⟩
  rw [optical hw le_rfl hs,zero_add] at he
  have hc (z : ℝ) (hz : u ≤ z) := abs_lt.mp (Real.dist_eq _ _ ▸ mem_ball.mp (hu z hz) :
    |Sheets.epoch o z - L| < δ/2)
  have hb := (abs_abs_sub_abs_le_abs_sub _ _).trans ((abs_sin_sub_sin_le (γ s) (γ 0)).trans he)
  linarith only [hθ,(abs_le.mp hb).1,(hc t ht).1,
    (hc (s+t) (ht.trans (le_add_of_nonneg_left hs))).2]

theorem launched (h : Survey o C) (hd : 0 < δ) :
    ∀ᶠ t in atTop, (∃ w, Later o w t) ∧ ∀ w, Later o w t → ∀ γ V,
      Particle.Geodesic w γ V → 2*δ ≤ |sin (γ 0)| → ∀ τ > 0, ∀ m : Device,
      Rates (m.events w γ) (m.value w γ V) (fun s => log (w.T s)) ∧
      Rates (m.events w γ) (m.value w γ V)
        (fun s => log (log (τ/Duration.left w γ V s))) := by
  filter_upwards [protection h hd,eventually_ge_atTop 0] with t ht hp
  exact ⟨from_time h hp,fun w hw γ V hg hθ τ hτ m =>
    flight (survey h hw) hg hd ((eventually_ge_atTop 0).mono (ht w hw γ V hg hθ)) hτ m⟩

end
end Tidal.Chronicles
