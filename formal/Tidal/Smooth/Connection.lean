import Tidal.Smooth.Uniform

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Strip Bounds Singular LocalWave
open scoped ContDiff
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {J : Set ℝ} {V : Set (ℂ × P)} {p : P} {a : ℝ} {w : Wave}
  {f : ℝ → ℂ × P → ℂ} {u : ℝ → ℂ × P → State} {Q : ℝ → ℂ × P → ℂ}

def Primitive (a : ℝ) (J : Set ℝ) (g : ℝ → ℝ) (v F : ℝ → ℝ → ℝ) :=
  ContDiffOn ℝ ∞ (Function.uncurry F) (Ici a ×ˢ J) ∧ F a = g ∧
    ∀ t ≥ a, ∀ x ∈ J, HasDerivWithinAt (fun r => F r x) (v t x) (Ici a) t

def drive (w : Wave) (K t x : ℝ) := density (w.y t x) * D (w.y t x) ^ 2 / K

def Lift (a : ℝ) (J : Set ℝ) (w : Wave) :=
  ∀ K : ℝ, 0 < K → ∀ g₁ g₂ : ℝ → ℝ, ContDiffOn ℝ ∞ g₁ J → ContDiffOn ℝ ∞ g₂ J →
    ∃ F₁ F₂, Primitive a J g₁ (fun t x => -w.q t x * drive w K t x) F₁ ∧
      Primitive a J g₂ (drive w K) F₂

theorem Series.integrate (hf : Series a V f) (ho : IsOpen V) (hJ : IsOpen J)
    (hp : ∀ x ∈ J, ((x:ℂ),p) ∈ V) {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g J)
    {v : ℝ → ℝ → ℝ} (hv : ∀ t ≥ a, ∀ x ∈ J, v t x = (f t (x,p)).re) :
    ∃ F, Primitive a J g v F := by
  let u := Disk.primitive (Disk.Segment.ray a) f
  refine ⟨fun t x => along u p t x + g x,
    ((hf.primitive ho).smooth ho hJ hp).add
      (hg.comp contDiffOn_snd (fun _ hz => hz.2)),?_,?_⟩
  · funext x
    simp [u,along,Disk.primitive,Disk.Segment.ray]
  · intro t ht x hx
    rw [hv t ht x hx]
    exact (real_velocity (primitive_rate (hf 0).base.cont t ht _ (hp _ hx))).add_const _

def feed (u : ℝ → ℂ × P → State) (K : ℝ) (t : ℝ) (y : ℂ × P) :=
  Complex.exp (u t y .l) * Complex.exp (u t y .d) ^ 2 / (K:ℂ)

theorem Cylinder.connection (h : Cylinder a V (Jets.axis P) u Q) (hJ : IsOpen J)
    (hp : ∀ x ∈ J, ((x:ℂ),p) ∈ V) (c : ℝ)
    (he : ∀ t ≥ a, ∀ x ∈ J, complexify (w.y t x) = u t (x,p) ∧
      (w.q t x:ℂ) = Q t (x,p) + c) :
    Lift a J w := by
  intro K _ g₁ g₂ hg₁ hg₂
  have hf : Series a V (feed u K) :=
    fun n => ((h.analytic .l n).exp.mul (h.analytic .d n).exp.sq).div _
  have hg : Series a V (fun t x => -(Q t x + (c:ℂ)) * feed u K t x) :=
    fun n => ((h.primitive n).add (Level.const c)).neg.mul (hf n)
  have hv (t : ℝ) (ht : a ≤ t) (x : ℝ) (hx : x ∈ J) : (drive w K t x:ℂ) = feed u K t (x,p) := by
    rw [feed,← (he t ht x hx).1]
    simp [drive,density,D,complexify,Complex.ofReal_exp]
  obtain ⟨F₂,h₂⟩ := hf.integrate h.domain hJ hp hg₂
    (v := drive w K) (fun t ht x hx => congrArg Complex.re (hv t ht x hx))
  obtain ⟨F₁,h₁⟩ := hg.integrate h.domain hJ hp hg₁
    (v := fun t x => -w.q t x * drive w K t x)
    (fun t ht x hx => congrArg Complex.re
      (show ((-w.q t x * drive w K t x:ℝ):ℂ) = _ by
        rw [Complex.ofReal_mul,Complex.ofReal_neg,(he t ht x hx).2,hv t ht x hx]))
  exact ⟨F₁,F₂,h₁,h₂⟩

end
end Tidal.Smooth
