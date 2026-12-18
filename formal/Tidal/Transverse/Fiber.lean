import Tidal.Transverse.Sheet
import Tidal.Statistics.Fiber

open Set Filter Topology Real
namespace Tidal.Transverse
noncomputable section
open Turn Shadow

open MeasureTheory

/-- One sheet, with the area, momentum and twist coordinate fixed.
Values of the map off its domain are immaterial. -/
def Realizes (C T p φ σ l z : ℝ) :=
  ∃ A : Train, Sheet A C σ ∧ A.T 0 = T ∧ A.o.p 0 = p ∧ A.o.φ 0 = φ ∧
    log (A.o.n 0) = l ∧ Shadow.phase A.r 0 = z

variable {C T p φ σ l l' z z' : ℝ}

theorem bounds {α : ℝ}
    (hs : ∀ A : Train, Polynomial A C → T ≤ A.T 0 → Strong A C α 1)
    (ht : 4*T^6 < exp T) (ha : Realizes C T p φ σ l z) (hb : Realizes C T p φ σ l' z') :
    |l-l'| ≤ 4*T^6*|z-z'| ∧ |z-z'| ≤ (4*T^3+1)*|l-l'| := by
  obtain ⟨A,a,ta,pa,fa,la,za⟩ := ha
  obtain ⟨B,b,tb,pb,fb,lb,zb⟩ := hb
  have h : Same A.o B.o := by
    have he : A.o.T 0 = B.o.T 0 := by simpa [Train.T,a.zero,b.zero] using ta.trans tb.symm
    have ez : A.o.s 0 = B.o.s 0 := by
      simpa [a.zero,b.zero] using (A.chain 0).left.trans (B.chain 0).left.symm
    exact ⟨a.start,b.start,by rw [← A.o.area_eq a.start.le,← B.o.area_eq b.start.le,he],
      ez,pa.trans pb.symm,fa.trans fb.symm⟩
  rw [← za,← zb,← la,← lb,← ta]
  exact bilip a b h (hs A a.toPolynomial ta.ge) (hs B b.toPolynomial tb.ge) (by rwa [ta])

/-- Restricted Lebesgue measure pushes forward to a measure bounded by
4 T^6 times Lebesgue measure, with no continuity or measurability
hypothesis on the selected trains. -/
theorem fibers (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (p φ σ : ℝ) (E : Set ℝ) (f : ℝ → ℝ), MeasurableSet E →
      (∀ l ∈ E, Realizes C T p φ σ l (f l)) → Fiber E f (4*T^6) := by
  filter_upwards [eventually_strong C (le_refl 1) (by norm_num : (1:ℝ)<3/2) (by norm_num),
    dominates zero_lt_one 6 4,eventually_ge_atTop (0:ℝ)] with T hs ht hp p φ σ E f he hf
  rw [one_mul] at ht
  have hu (l : ℝ) (hl : l ∈ E) (k : ℝ) (hk : k ∈ E) :=
    bounds hs ht (hf _ hl) (hf _ hk)
  have hh : LipschitzOnWith ⟨4*T^3+1,by positivity⟩ f E :=
    LipschitzOnWith.of_dist_le_mul fun l hl k hk => by
      rw [Real.dist_eq,Real.dist_eq]
      exact (hu l hl k hk).2
  refine ⟨he,hh.continuousOn.aemeasurable he,?_,by positivity,fun l hl k hk => (hu l hl k hk).1⟩
  intro l hl
  obtain ⟨A,a,ta,_,_,_,ha⟩ := hf _ hl
  have h := (hs A a.toPolynomial ta.ge).regular
  rw [← ha]
  exact ⟨h.exactPhase _,h.irrational _⟩

theorem typical (C : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ (p φ σ : ℝ) (E : Set ℝ) (f : ℝ → ℝ), MeasurableSet E →
      (∀ l ∈ E, Realizes C T p φ σ l (f l)) →
      ∀ᵐ l ∂volume.restrict E, GoodBase E f l := by
  filter_upwards [fibers C] with T hT p φ σ E f he hf using (hT p φ σ E f he hf).almost_every_base

end
end Tidal.Transverse
