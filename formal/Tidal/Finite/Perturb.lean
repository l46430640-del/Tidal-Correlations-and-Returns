import Tidal.Finite.Stable

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Flux State Selection
open scoped Classical

/-! On each compact initial segment every sufficiently small
amplitude works, including amplitudes with no asymptotic coding. -/

variable {b : Train} {U : Base} {l C δ : ℝ}

theorem varied (hb : Launch b (datum U l)) :
    ∃ a : ℝ → Train, ∀ ε, Launch (a ε) (datum U (l+ε)) := by
  have hp : U 1 ≠ 0 := by
    have hq := b.o.simple (b.starts 0) (b.chain 0).left
    rw [hb.zero] at hq
    change chart b.o 0 2 ≠ 0 at hq
    rwa [hb.chart_zero] at hq
  suffices ∀ ε : ℝ, ∃ a, Launch a (datum U (l+ε)) from Classical.axiomOfChoice this
  intro ε
  have hd : Flux.Active (datum U (l+ε)) := add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero hp) (sq_nonneg _)
  obtain ⟨o,h0,he⟩ := exists_orbit hd
  obtain ⟨z,hz,hc⟩ := Orbit.sequence h0.le (show o.s 0 = 0 from by
    change chart o 0 1 = 0; rw [he]; rfl)
  exact ⟨⟨o,z,hc⟩,h0,hz,he⟩

theorem perturb (hb : Launch b (datum U l)) (e : Controlled b C)
    (hv : ∀ j, Verified b j δ) (h : ∀ j, Strict b j δ) (J : ℕ) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∃ a, Launch a (datum U (l+ε)) ∧ Tube b a δ J := by
  obtain ⟨a,ha⟩ := varied hb
  apply ultra
  intro u hu
  have m : Nearby u a b := by
    refine ⟨fun i => (ha i).start,fun i => (ha i).zero,hb.start,hb.zero,?_⟩
    simp only [fun i => (ha i).chart_zero,hb.chart_zero,datum_eq]
    have ht : Tendsto id u (𝓝 (0:ℝ)) := tendsto_id.mono_left hu
    apply tendsto_pi_nhds.mpr
    intro k
    fin_cases k
    all_goals first | exact tendsto_const_nhds | simpa only [add_zero,id] using! ht.const_add l
  exact (m.tube e J hv h).mono fun i hi => ⟨a i,ha i,hi⟩

end
end Tidal.Finite
