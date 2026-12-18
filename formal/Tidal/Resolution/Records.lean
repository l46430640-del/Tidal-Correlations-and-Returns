import Tidal.Resolution.Series
import Tidal.Echo.Experiments

open Set Filter Topology Real
namespace Tidal.Resolution
noncomputable section
open BianchiIX Entropy MeasureTheory
open Deviation (bit median Agree)
open Letter (bits)
open Crossover (size size_pos log_size_pos First)
open scoped Classical ENNReal
open Echo (Legal graft)
open Metric (closedBall mem_closedBall)

variable {E : Set ℝ} {f : ℝ → ℝ} {x y K : ℝ} {r : ℕ → ℝ}

def Separated (E : Set ℝ) (r : ℕ → ℝ) (x : ℝ) (q : ℕ → ℝ)
    (U : ℕ → Bool) (L : ℕ → ℕ) (V : E → ℕ → Bool) (P : E → ℕ → ℕ) :=
  ∀ C : ℝ, ∀ᶠ n in atTop, ∀ y : E, (∀ i < n, L i = P y i) →
    (U n ≠ V y n ∨ L n ≠ P y n) → C*(r n)^2 < q n ^ 2 * |x-y|

theorem fiber (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f) :
    ∃ K, Fiber E f K := by
  obtain ⟨K,_,hk⟩ := h.comparison
  exact ⟨exp K,he,hf.aemeasurable,
    fun x hx => h.regular.point _ (mem_image_of_mem f hx),(exp_pos _).le,
    fun x hx y hy => (hk x hx y hy).1⟩

theorem separated (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Scale r) (hs : Summable r) :
    ∀ᵐ x ∂volume.restrict E, Separated E r x (Q (f x)) (bits (f x)) (digit (f x))
      (fun y => bits (f y)) (fun y => digit (f y)) := by
  obtain ⟨_,hb⟩ := fiber h he hf
  obtain ⟨K,_,hK⟩ := h.comparison
  filter_upwards [ae_restrict_mem he,hb.pull (protects hr hs)] with x hx hu C
  have hp : Point (f x) := hb.image x hx
  filter_upwards [hu (exp K*C)] with n hn y ht hd
  have hy : Point (f y) := hb.image y y.2
  have ha : Agree n (f x) (f y) := by
    intro i hi
    apply PNat.eq
    rw [hp.nat_digit,hy.nat_digit]
    exact ht _ hi
  have hh := (hn (f y) hy ⟨ha,hd⟩).trans_le (mul_le_mul_of_nonneg_left
    (hK _ hx _ y.2).2 (sq_nonneg _))
  apply lt_of_mul_lt_mul_left _ (exp_pos K).le
  rwa [← mul_assoc, mul_left_comm (exp K) (Q _ _ ^ 2)]

/-- For any prescribed sequence of scales, the two record tests are
complementary almost everywhere, with no monotonicity assumption. -/
structure Sharp (E : Set ℝ) (r : ℕ → ℝ) (x : ℝ) (q : ℕ → ℝ)
    (U : ℕ → Bool) (L : ℕ → ℕ) (V : E → ℕ → Bool) (P : E → ℕ → ℕ) : Prop where
  converges : Summable r ↔ Separated E r x q U L V P
  diverges : ¬Summable r ↔ SmallSteps E r x q U L V P

theorem exclusive {q : ℕ → ℝ} {U : ℕ → Bool} {L : ℕ → ℕ}
    {V : E → ℕ → Bool} {P : E → ℕ → ℕ} (hs : Separated E r x q U L V P)
    (hd : SmallSteps E r x q U L V P) : False := by
  obtain ⟨n,⟨y,_,hy,_,_,ht⟩,hn⟩ :=
    ((hd 1 one_pos 1 one_pos).and_eventually (hs 1)).exists
  have h : L n+1 = P y n ∨ P y n+1 = L n := ht.1
  exact (hn y (fun i hi => ht.2.1 i (by omega)) (.inr (by omega))).not_ge hy.le

theorem sharp (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Scale r) :
    ∀ᵐ x ∂volume.restrict E, Sharp E r x (Q (f x)) (bits (f x)) (digit (f x))
      (fun y => bits (f y)) (fun y => digit (f y)) := by
  by_cases hs : Summable r
  · filter_upwards [separated h he hf hr hs] with x hx
    exact ⟨iff_of_true hs hx,iff_of_false (not_not.mpr hs) (exclusive hx)⟩
  obtain ⟨_,hb⟩ := fiber h he hf
  filter_upwards [quiet hb hf hr hs] with x hx
  exact ⟨iff_of_false hs (fun h => exclusive h hx),iff_of_true hs hx⟩

open Letter

/-- The same test for the readings themselves. Clocks, axes, and the
choice of cut may vary from one location or trial to another. -/
theorem observed {A C : ℝ} (h : Echo.Uniform E f) (he : MeasurableSet E) (hf : Measurable f)
    (hr : Scale r) :
    ∀ᵐ x ∂volume.restrict E,
      ∀ (b : Logbook A C (f x)) (e : ∀ y : E, Logbook A C (f y)),
      ∀ (g : Weaver.Metric) (g' : E → Weaver.Metric),
      ∀ (a : Axes b) (j : ℕ → Scan.Cut)
        (a' : ∀ y : E, Axes (e y)) (j' : E → ℕ → Scan.Cut),
      Readings g a → (∀ y, Readings (g' y) (a' y)) →
      Sharp E r x (fun n => (b.continuants n).1)
        (Scan.word (a.signal g) j) (Scan.lengths (a.signal g) j)
        (fun y => Scan.word ((a' y).signal (g' y)) (j' y))
        (fun y => Scan.lengths ((a' y).signal (g' y)) (j' y)) := by
  filter_upwards [sharp h he hf hr,ae_restrict_mem he] with x hs hx b e g g' a j a' j' hw hv
  have hp := h.regular.point _ (mem_image_of_mem f hx)
  simp only [b.Q_eq hp,hw.bits,hw.digits,b.word_eq,b.digits,
    fun y => (hv y).bits (j' y),fun y => (hv y).digits (j' y),Logbook.word_eq,Logbook.digits]
  exact hs

end
end Tidal.Resolution
