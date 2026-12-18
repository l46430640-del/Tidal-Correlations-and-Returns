import Tidal.Percentile.Test
import Tidal.Science.Realign

open Set Filter Topology Real
namespace Tidal.Percentile
noncomputable section
open BianchiIX Entropy Deviation Crossover MeasureTheory Letter
open scoped Classical ENNReal

variable {A C x y ε r : ℝ} {k n : ℕ}

def series (k : ℕ) (x : ℝ) (i : ℕ) :=
  key (fun j : Fin k => digit x (i+j))

theorem Fine.stream (h : Fine k r) (hx : Point x) (i : ℕ) :
    |series k x i - Ranks.rank (gaussMap^[i] x)| ≤ r := by
  refine h _ _ ⟨hx.iter i,fun j => ?_⟩
  change digit (gaussMap^[i] x) j = digit x (i+j)
  unfold digit
  rw [Nat.add_comm i,Function.iterate_add_apply]

theorem blocks (b : Logbook A C x) (c : Logbook A C y) (k n : ℕ) (s t : ℝ) :
    comparisons b c n (Finset.range n) (Finset.range n) k (test s t) =
      joint (Finset.range (n-(k-1))) (series k x) (series k y) s t := by
  rw [joint,rate_sum]
  simp only [comparisons,Finset.card_range,Letter.segment,b.digits,c.digits,range_index]
  rfl

def weight (ε : ℝ) (n : ℕ) := 2*ramp (horizon ε) n

theorem weight_eq (ε : ℝ) (n : ℕ) :
    weight ε n = max (1-horizon ε/n) 0 := by
  unfold weight ramp; ring

theorem weight_unit (he : 0 ≤ horizon ε) (n : ℕ) : weight ε n ∈ Icc (0:ℝ) 1 := by
  rw [weight_eq]
  exact ⟨le_max_right ..,max_le (sub_le_self _ (by positivity)) zero_le_one⟩

variable {δ d σ l a e c₀ : ℝ} {u : Flux.Base} {D : Set ℝ} {w : ℕ → ℕ → ℝ}
  {v t : Particle.Velocity} {p : Family δ d C σ l c₀ u D}
  {b : Logbook (u 0) C (Selection.record u l)}
  {z : ∀ ε, Logbook (u 0) C (phases u l D ε)}

theorem recorded (h : p.Pairing w a e v t b z) (hk : Fine k r) (hr : 0 < r) :
    ∃ n₀, ∀ᶠ ε in 𝓝[D] 0, 0 ≤ horizon ε ∧ ∀ n ≥ n₀,
      Fits (weight ε n) (3*r) (Finset.range (n-(k-1)))
        (series k (Selection.record u l)) (series k (phases u l D ε)) := by
  obtain ⟨η,hη,n₀,hm⟩ := h.mixture k hr
  refine ⟨n₀,?_⟩
  have hl := p.selection.law
  filter_upwards [hm,(horizon_top.mono_left (nhdsWithin_mono _ hl.positive)).eventually
    (eventually_ge_atTop 0)] with ε he hh
  refine ⟨hh,fun n hn s t => ?_⟩
  have hs : Finset.range n ∈ keep η n :=
    kept.mpr ⟨Finset.Subset.refl _,by rw [Finset.card_range,sub_self]; positivity⟩
  have hf := (he n hn _ hs).2 (test s t) (test_bound s t)
  rw [blocks,probability,probability] at hf
  rw [show 3*r = r+2*r by ring]
  exact (abs_sub_le _ (mass (weight ε n) (event k s t)) _).trans
    (add_le_add hf (hk.bound (weight_unit hh n) hr.le s t))

end
end Tidal.Percentile
