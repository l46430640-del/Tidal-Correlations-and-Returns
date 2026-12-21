import Tidal.ClockLimit.Launch
import Tidal.ClockLimit.Speed

open Set Filter Topology Metric MeasureTheory
namespace Tidal.ClockLimit
noncomputable section
open scoped NNReal

open Real Weaver Quadrature Geometry Regularity Pilot
open scoped ContDiff Classical
open Particle (Velocity)
variable {s : Model} {Y : ℕ → World} {hY : ∀ n, Solution s.P (Y n)}
  {ι : Type} {l : Filter ι} {p : Point} {t A B x ε : ℝ} {b : Launch} {d : Bool}

open FreeFall
variable {K : Set Launch}

/-- Approaching the null cone costs the whole lifetime, uniformly also
over the late members of any approximating sequence. -/
theorem vanishing (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) (hε : 0 < ε) :
    ∃ V : Set Launch, IsCompact V ∧ ∀ᶠ n in atTop, ∀ b : Launch,
      b.2 0 ∈ Icc 0 s.P → b ∉ V →
      lifetime s true b < ε ∧ lifetime (change s (hY n)) true b < ε := by
  obtain ⟨B,hB,hb⟩ := h (3/(ε/2)) (by positivity)
  obtain ⟨Z,hZ,hz,hf⟩ := box hY ha B
  obtain ⟨L,hl⟩ := controls s.K hZ
  refine ⟨_,bounded s hZ (cap s.A B L (ε/2)),?_⟩
  have small {f : Model} (hB : f.A ≤ B) (hz : Inside f B Z) (hl : Controls f.K Z L)
      (hb : ∀ x ∈ Icc 0 f.P, 3/(ε/2) < f.theta (B,x)) (b : Launch)
      (hx : b.2 0 ∈ Icc 0 f.P) (hv : b ∉ launchSet f Z (cap f.A B L (ε/2))) :
      lifetime f true b < ε := by
    have hg : cap f.A B L (ε/2) < gamma f b f.A :=
      lt_of_not_ge (fun he => hv (enclosed hx (hz f.A ⟨le_rfl,hB⟩ _) he))
    have he := short hz hl hB (half_pos hε) hg
    have ht := ((bound f true b hB (half_pos hε) hb).2 B le_rfl).2
    unfold left at ht
    linarith only [he,ht]
  filter_upwards [expansion_strip hY ha hb,hf] with n hn hi b hx hv
  exact ⟨small hB hz hl hb b hx hv,small (f := change s (hY n)) hB hi hl hn b hx hv⟩

theorem fast {f : Model} (hf : f.A = s.A)
    (h : lifetime s true b < ε) (h' : lifetime f true b < ε) :
    Close s f true b ε := by
  have hx (g : Model) (t : ℝ) (ht : g.A ≤ t) :
      0 ≤ elapsed g true b t ∧ elapsed g true b t < lifetime g true b :=
    ⟨(zero g true b).symm.trans_le ((increasing g true b).monotoneOn (mem_Ici.mpr le_rfl) ht ht),
      (finite ..).2 _ ht⟩
  refine ⟨?_,fun t ht => ?_⟩
  · rw [abs_lt]
    constructor <;> linarith only [h,h',hx s s.A le_rfl,hx f f.A le_rfl]
  unfold left
  rw [abs_lt,abs_lt]
  constructor <;> constructor <;>
    linarith only [h,h',hx s t ht,hx f t (hf.trans_le ht)]

theorem all_launches (h : Focuses s) (hY : ∀ n, Solution s.P (Y n))
    (ha : Prescription.Asymptotic s.A Y s.g) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b : Launch, b.2 0 ∈ Icc 0 s.P →
      Close s (change s (hY n)) true b ε := by
  obtain ⟨V,hV,hv⟩ := vanishing h hY ha hε
  filter_upwards [hv,clocks h hY ha hV hε] with n hn hc a ha'
  by_cases hi : a ∈ V
  · exact hc true a hi
  exact fast rfl (hn a ha' hi).1 (hn a ha' hi).2

end
end Tidal.ClockLimit
