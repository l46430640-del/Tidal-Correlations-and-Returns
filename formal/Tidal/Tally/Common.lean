import Tidal.Tally.Instruments
import Tidal.Generic.Survey

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Tally
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Particle Tides
open Timing Duration
open scoped Classical
variable {o : Orbit} {a : Train} {γ : ℝ → ℝ} {v : ℝ → Velocity}
    {C x τ δ K M t θ z : ℝ} {J : ℕ → ℕ} {w : Schedule a J} {i k : ℕ}

open Generic

def Calendar (x : ℝ) (γ : ℝ → ℝ) (w : Schedule a J) : Prop :=
  Law x γ w log (fun L t => a.o.T t < L) ∧
  (∀ τ > 0, Law x γ w sL (fun L t => t < Cutoff.cutoff a.o γ τ L)) ∧
  (∀ v, Geodesic a.o γ v → ∀ τ > 0, Law x γ w sL (fun L t => τ/L < left a.o γ v t)) ∧
  (∀ θ, (∀ t, γ t = θ) → ∀ τ > 0,
    Law x γ w sL (fun L t => τ/L < left a.o γ (fun _ => Rest.still) t)) ∧
  ∀ H ≥ (0:ℝ), ∀ B ≥ (0:ℝ), ∃ᶠ i in atTop,
    B*(H + Trim.amount (length γ w) i) < length γ w i


variable (p : Cutoff.Track a γ C δ) (e : Chain a x J C) (r : Record a J γ w)
include p e r

theorem calendar (g : Standard x) (hz : a.o.a = 0) : Calendar x γ w := by
  refine ⟨area p e r g,fun τ _ => curvature p e r g τ,
    fun _ hv _ hτ => flight p e r g hv hτ,?_,?_⟩
  · intro θ h τ hτ
    convert! normal p e r g hz θ hτ using 1
    rw [show γ = fun _ => θ from funext h]
  intro H hH B hB
  rw [funext (digit p e r)]
  apply (g.individual.dominant (B*(H+1))).mp
  filter_upwards [eventually_gt_atTop 0] with i hi hh
  have hp : 1 ≤ Trim.raw x i := by
    apply le_trans _ (Trim.raw_mono x hi)
    rw [Trim.raw_succ]
    simpa [Trim.raw] using (show 1 ≤ (Entropy.digit x 0:ℝ) by
      exact_mod_cast e.digit_pos 0)
  rw [Trim.amount_eq]
  refine lt_of_le_of_lt ?_ hh
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  linarith only [le_mul_of_one_le_right hH hp]

omit p e r in
/-- A common radial restart works for the whole closed arc. Neither
the exceptional set nor the restart depends on the chosen boosts. -/
theorem common (h : Survey o C) (hd : 0 < δ) (L : ℝ) :
    ∃ d ≥ L, ∃ a : Train, ∃ x J, Later o a.o d ∧ L ≤ a.T 0 ∧
      Standard x ∧ Chain a x J C ∧ ∀ γ, travelling a.o γ → 2*δ ≤ |sin (γ 0)| →
        ∃ w : Schedule a J, Cutoff.Track a γ C δ ∧ Record a J γ w ∧
          length γ w = Entropy.digit x ∧ Calendar x γ w := by
  obtain ⟨d,u,σ,l,a,ht,hu,b⟩ := checkpoint h.returns hd L
  obtain ⟨j,hj⟩ := Timing.chain b.family b.member b.launch
  refine ⟨d,ht,a,_,j,b.later h.zero rfl,hu.trans b.launch.T_eq.ge,b.law,hj,?_⟩
  intro γ hγ hθ
  have he := b.protected_path hγ hθ
  obtain ⟨s,hs⟩ := Pulse.record hj he
  have hg : Cutoff.Track a γ C δ := ⟨b.control,b.launch.zero.trans b.launch.start.symm,b.stable,he⟩
  exact ⟨s,hg,hs,funext (digit hg hj hs),calendar hg hj hs b.law b.launch.start⟩

end
end Tidal.Tally
