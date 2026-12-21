import Tidal.Prescription.Flight

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}
open Quadrature Reduced Pilot Island Landing
variable {g G : World} {W : Fin N → World} {D : Fin N → Set ℝ} {T : Fin N → ℝ}
  {o : Turn.Orbit} {s c δ B M A : ℝ} {R : ℝ → ℝ} {m : Charge} {p : Plane}
  {α : Plane → Plane} {β : ℝ → Plane} {n : ℤ} {L : Set Plane}
open Regularity
variable {μ : Plane} {Ξ E Λ C : ℝ} {F : Set ℝ} {k : ℕ}

structure Trial (hg : Solution P g) (hG : Solution P G) (hp : 0 < P) (hΞ : 0 < Ξ)
    (A B ε : ℝ) (k : ℕ) (f : ℝ → ℝ) (F : Set ℝ) : Prop where
  arcs : Arcs F
  inside : F ⊆ Ico 0 P
  physics : Kasner G F
  accuracy : Close k A ε (full G) (full g)
  normals : volume {x ∈ Ico 0 P | ¬Successful g G F x (f x) ε} ≤ ENNReal.ofReal ε
  flights : ∀ μ, ‖μ‖ ≤ B → volume (escape hg hG hp hΞ A B ε f μ) ≤ ENNReal.ofReal ε

theorem shrink (M B : ℝ) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), d ≤ ε ∧
      ENNReal.ofReal d + ENNReal.ofReal d ≤ ENNReal.ofReal ε ∧
      ENNReal.ofReal d * ENNReal.ofReal (factor M B) ≤ ENNReal.ofReal ε := by
  have hf : 0 ≤ factor M B := by unfold factor Impulse.box; positivity
  obtain ⟨d,hd,h⟩ := exists_between (show 0 < ε/(2+factor M B) by positivity)
  rw [lt_div_iff₀ (by positivity)] at h
  have hh := mul_nonneg hd.le hf
  rw [mul_add] at h
  refine ⟨d,hd,by linarith,?_,?_⟩
  · rw [← ENNReal.ofReal_add hd.le hd.le]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [← ENNReal.ofReal_mul hd.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem Successful.relax (hs : Successful g G F x q d) (he : d ≤ ε) :
    Successful g G F x q ε := by
  rcases hs with h|⟨h,h₁,h₂⟩
  · exact .inl h
  exact .inr ⟨h,h₁,h₂.trans_le he⟩

theorem Received.relax {a : ℝ → ℝ} (hs : Received g G a q d) (he : d ≤ ε) :
    Received g G a q ε := by
  rcases hs with h|⟨h,v,h₁,h₂⟩
  · exact .inl h
  exact .inr ⟨h,v,h₁,h₂.trans_le he⟩

theorem allowance (hd : 0 < d) (N : ℕ) : ∃ δ > (0 : ℝ), N*δ ≤ d := by
  refine ⟨d/(N+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

/-- Choose the area budgets after the compact set of momenta is fixed.
The bound is independent of the radial datum used at other stages. -/
theorem trial (ho : Generic.Survey o C) (hg : Radial o κ c θ P g)
    (hf : Profile f) (hΞ : 0 < Ξ) (hB : P ≤ B) (hε : 0 < ε) (k : ℕ) :
    ∃ G F, ∃ hG : Solution P G, Trial hg.toSolution hG (period_pos hg.freq) hΞ
      (clock o κ o.a) B ε k f F := by
  let M := max (Impulse.cap o κ c) (max B Ξ⁻¹)
  have hl : Impulse.Limit o κ c M := Impulse.limit (le_max_left ..)
  have hm (μ : Plane) (hμ : ‖μ‖ ≤ B) : Impulse.Fixed (charge Ξ μ) M := by
    have hb : B ≤ M := le_trans (le_max_left ..) (le_max_right ..)
    have he (i) : |μ i| ≤ M := (norm_le_pi_norm μ i).trans (hμ.trans hb)
    exact ⟨hΞ,le_trans (le_max_right ..) (le_max_right ..),he 0,he 1⟩
  obtain ⟨d,hd,he,h₀,h₁⟩ := shrink M B hε
  obtain ⟨N,r,K,a,b,Z,h,hv⟩ := design (period_pos hg.freq) hf κ θ hd (ENNReal.ofReal_pos.mpr hd).ne'
  obtain ⟨δ,hδ,hδ'⟩ := allowance hd N
  obtain ⟨R,hr⟩ := hg.travel (Exposure.regular ho)
  obtain ⟨s,hs,hu⟩ := ((eventually_ge_atTop o.a).and
    ((hr.limit.comp (Reduced.top o κ)).eventually (ge_mem_nhds h.margin))).exists
  obtain ⟨G,W,T,D,H,ha,hb⟩ := many ho hg hs hr hu h.room (h.admits Subset.rfl) hδ
    hΞ (isCompact_closedBall (0:Launch) B) hε (lt_min h.margin one_pos) k (clock o κ o.a)
  obtain ⟨ha',hi,hk⟩ := arcs H
  refine ⟨G,region D Z,H.joined.result,ha',hi,hk,ha,?_,fun μ hμ => ?_⟩
  · apply le_trans (measure_mono _) ((normal_budget H h hδ' hv).trans h₀)
    exact fun _ hx => ⟨hx.1,fun hn => hx.2 (hn.relax he)⟩
  apply le_trans (measure_mono _) ((flight_budget H h hδ' hv hΞ hB hμ hb hl (hm μ hμ)).trans h₁)
  exact fun _ hx => ⟨hx.1,fun hn => hx.2 (hn.relax he)⟩

end
end Tidal.Prescription
