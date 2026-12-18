import Tidal.Sensor.Single

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX
variable {A C x η B : ℝ} {b : Logbook A C x} {k i : ℕ} {τ : ℝ}

theorem was_later (hl : k < i) (ht : τ ∈ b.windowAt i) : k ≤ epoch b τ := by
  have he := arc_order (b.chain.increasing hl) (contains _ _) (b.within_arc (b.between ht).1)
  exact (b.chain.uniform_late k).trans (b.a.o.T_le (b.a.starts _) he)

theorem budget {K η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∃ m : ℕ, ∀ {A C x : ℝ} (b : Logbook A C x),
      ∀ i ≥ m, ∀ τ ∈ b.windowAt i,
        B^2 * exp ((2-η)*epoch b τ) ≤ exp (2*epoch b τ-K*log (epoch b τ)) := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((Selection.log_dominated 1 (2*K/η)).and
    (eventually_ge_atTop (2*B^2/η)))
  obtain ⟨k,hk⟩ := exists_nat_gt L
  refine ⟨k+1,?_⟩
  intro A C x b i hi τ ht
  obtain ⟨hl,hh⟩ := hL _ (hk.le.trans (was_later hi ht))
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hη] at hl
  rw [div_le_iff₀ hη] at hh
  have he : B^2 ≤ exp (B^2) := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hl,hh]

def Fits (η : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (i : ℕ) (N : Mat) :=
  ∃ τ ∈ b.windowAt i, ∃ f : Axes b,
    Optics.weight (f.weyl g τ-N) ≤ exp ((2-η)*epoch b τ)

/-- A noise allowance uniform over all launch velocities. For zero B
only exact matrices occur; positive B permits an error inversely
proportional to the square of the initial Lorentz factor. -/
def Weighted (η B : ℝ) (b : Logbook A C x) (g : Weaver.Metric) (i : ℕ) (N : Mat) :=
  ∃ τ ∈ b.windowAt i, ∃ f : Axes b,
    b.start.G^2 * Optics.weight (f.weyl g τ-N) ≤ B^2 * exp ((2-η)*epoch b τ)

theorem Fits.weighted {g : Weaver.Metric} {N : Mat} (h : Fits η b g i N)
    (hb : b.start.G ≤ B) : Weighted η B b g i N := by
  obtain ⟨τ,ht,f,he⟩ := h
  exact ⟨τ,ht,f,mul_le_mul (pow_le_pow_left₀ (b.geodesic.unit _ le_rfl).1.le hb 2)
    he (sqrt_nonneg _) (sq_nonneg _)⟩

theorem Weighted.exact (η B : ℝ) (g : Weaver.Metric) (f : Axes b)
    (ht : τ ∈ b.windowAt i) : Weighted η B b g i (f.weyl g τ) :=
  ⟨τ,ht,f,by simp [Optics.weight,Optics.power]; positivity⟩

def symbol (N : Mat) := Deviation.bit (Dial.q N-1)
def length (N : Mat) := ⌊1/(Dial.q N-1)⌋₊

theorem uniform (A C : ℝ) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (B : ℝ) (n : ℕ) :
    ∃ m : ℕ, ∀ {x} {b : Logbook A C x} {g}, Clear d b → Actual g b →
      ∀ i ≥ m, ∀ N, Weighted η B b g i N →
        Decodes b i n (Dial.q N-1) ∧ symbol N = b.word i ∧ length N = b.length i := by
  obtain ⟨K,_,m,h⟩ := accurate A C hd one_pos n
  obtain ⟨j,hj⟩ := budget (K := K) hη B
  refine ⟨max m j,?_⟩
  rintro x b g hb p i hi N ⟨τ,ht,f,he⟩
  obtain ⟨hu,hv⟩ := max_le_iff.mp hi
  have hx := he.trans (hj b i hv τ ht)
  have h' := (h hb p i hu τ ht f N hx (Dial.q N-1) (by rw [sub_self,abs_zero]; positivity)).1
  exact ⟨h',h'.2 0 (Nat.zero_le _)⟩

end Sensor

end
end Tidal.Letter
