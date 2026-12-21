import Tidal.Smooth.Flow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Smooth
noncomputable section
open scoped NNReal

open Disk Strip Bounds Singular LocalWave
open scoped ContDiff
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {s : Scale α} {A : α → ℝ} {ha : Late s A} {R : Submodule ℝ X} {e : X}
  {u : α × ℝ → X → State} {Q : α × ℝ → X → ℂ}

def modelFields (u : α × ℝ → X → State) (i : α) (t : ℝ) := u (i,t)
def modelQ (Q : α × ℝ → X → ℂ) (i : α) (t : ℝ) := Q (i,t)

theorem uniform (h : Model (Band.ray ha) R e u Q) :
    ∃ k, ∀ᶠ i in s.l, Cylinder (A i) (ball 0 (s.size k i)) e (modelFields u i) (modelQ Q i) ∧
      ∀ x ∈ ball 0 (s.size k i), x ∈ R → ∀ t ≥ A i,
        complexify (LocalWave.restrict (u (i,t) x)) = u (i,t) x ∧ (Q (i,t) x).im = 0 := by
  have hf := h.exact.1
  have hq := h.potential
  have hu := eventually_all.mpr hf.reg
  have ht := eventually_all.mpr hf.time
  obtain ⟨k,hk⟩ := Scale.uniform.mp (slices.mp
    (hu.and (ht.and (hq.reg.and hq.time))))
  refine ⟨k,?_⟩
  filter_upwards [hk] with i hi
  have H {t : ℝ} (ht' : t ∈ Ici (A i)) {x : X} (hx : x ∈ ball 0 (s.size k i)) :=
    hi x (mem_ball_zero_iff.mp hx) t ht'
  refine ⟨⟨isOpen_ball,?_,fun j _ hr _ hx => (H hr hx).2.1 j,?_,
    fun _ hr _ hx => (H hr hx).2.2.2⟩,?_⟩
  · intro j
    exact ⟨fun _ hz => ((H hz.1 hz.2).1 j).joint.mono
      (Set.prod_mono Subset.rfl (subset_univ _)),fun _ hr _ hx => ((H hr hx).1 j).diff⟩
  · exact ⟨fun _ hz => (H hz.1 hz.2).2.2.1.joint.mono
      (Set.prod_mono Subset.rfl (subset_univ _)),fun _ hr _ hx => (H hr hx).2.2.1.diff⟩
  · intro x hx hr t ht'
    exact ⟨LocalWave.of_real (fun j => ((H ht' hx).1 j).real hr),(H ht' hx).2.2.1.real hr⟩

def Regular (a : ℝ) (J : Set ℝ) (w : Wave) :=
  (∀ j, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => w.y z.1 z.2 j) (Ici a ×ˢ J)) ∧
    ContDiffOn ℝ ∞ (Function.uncurry w.q) (Ici a ×ˢ J)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {J : Set ℝ} {V : Set (ℂ × P)} {p : α → P}
  {u' : α × ℝ → ℂ × P → State} {Q' : α × ℝ → ℂ × P → ℂ} {i : α}

theorem Cylinder.regular (h : Cylinder (A i) V (Jets.axis P) (modelFields u' i) (modelQ Q' i))
    (hJ : IsOpen J) (hp : ∀ x ∈ J, ((x:ℂ),p i) ∈ V) (c : α → ℝ) :
    Regular (A i) J (onRay u' Q' p c i) :=
  ⟨fun j => (h.analytic j).smooth h.domain hJ hp,
    (h.primitive.smooth h.domain hJ hp).add contDiffOn_const⟩

end
end Tidal.Smooth
