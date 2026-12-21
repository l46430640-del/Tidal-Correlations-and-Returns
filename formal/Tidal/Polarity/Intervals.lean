import Tidal.Polarity.Law

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Polarity
noncomputable section
open scoped NNReal

open BianchiIX Entropy Real
open scoped ENNReal Classical
variable {x y : ℝ} {b c : Bool} {E F : Set (Bool × ℝ)} {n i j k : ℕ}
open Shadow Timing
variable {a : Train} {J : ℕ → ℕ} {C t u v : ℝ} {m : ℕ}

variable {N : ℝ → ℕ} {P : ℕ → Prop} {r : ℕ → ℝ} {B : Set ℝ}

theorem Law.interval (h : Law a N) (b c : Bool) (hr : Faithful a r) (hu : 1 ≤ u)
    (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    frequencyAt N b c (fun i => r i ∈ B) (half v-half u) := by
  have h1 := h.read b c hu (hr.strict hu)
  have h2 := h.read b c (hu.trans hv) (hr.weak (hu.trans hv))
  have h3 := h2.diff h1 (fun i hi => hi.le.trans hv)
  refine frequencyAt.squeeze (P := fun i => r i ∈ Ioo u v) ?_ h3 ?_ ?_
  · rcases hv.eq_or_lt with he|he
    · subst v
      simp [frequencyAt,events]
    have hl' := h.read b c hu (hr.weak hu)
    have hu' := h.read b c (hu.trans he.le) (hr.strict (hu.trans he.le))
    have hi := hu'.diff hl' (fun i hi => hi.trans_lt he)
    simpa only [not_le,mem_Ioo,and_comm] using hi
  · exact Eventually.of_forall fun _ hi => hl hi
  exact Eventually.of_forall fun _ hi => ⟨(hh hi).2,not_lt.mpr (hh hi).1⟩

def all (P : ℕ → Prop) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if P i then 1 else 0

theorem decompose (P : ℕ → Prop) (n : ℕ) :
    all P n = events false false P n + events false true P n := by
  unfold all events
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases side false i <;> simp

theorem combined {d : ℝ} (h : ∀ c, frequencyAt N false c P d) :
    Tendsto (fun s => all P (N s)/s) atTop (𝓝 (2*d)) := by
  rw [two_mul]
  exact ((h false).add (h true)).congr fun s => by rw [decompose,add_div]

theorem Law.full (h : Law a N) (hr : Faithful a r) (hu : 1 ≤ u)
    (hv : u ≤ v) (hl : Ioo u v ⊆ B) (hh : B ⊆ Icc u v) :
    Tendsto (fun s => all (fun i => r i ∈ B) (N s)/s) atTop
      (𝓝 (6*(log v-log u)/π^2)) := by
  rw [show 6*(log v-log u)/π^2 = 2*(half v-half u) by unfold half; ring]
  exact combined fun c => h.interval false c hr hu hv hl hh

theorem Law.era (h : Law a N) (hr : Faithful a r) :
    Tendsto (fun s => all (fun i => r i < 2) (N s)/s) atTop (𝓝 (1/Entropy.h)) := by
  rw [show 1/Entropy.h = 2*half 2 by unfold half Entropy.h; rw [one_div,inv_div]; ring]
  exact combined fun c => h.read false c one_le_two (hr.strict one_le_two)

end
end Tidal.Polarity
