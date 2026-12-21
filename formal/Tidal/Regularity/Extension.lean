import Tidal.Regularity.Limits
import Tidal.Quadrature.Line

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Real Quadrature Stability
open scoped ContDiff ENat
variable {ι κ : Type} [Fintype ι] [Fintype κ] {E : System ι} {A P : ℝ} {f : Point → Vec ι}
  {b : κ → ℝ → ℝ} {σ : Basis ι → Vec κ}

structure Start (P : ℝ) (b : κ → ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (b i)
  loop : ∀ i, Function.Periodic (b i) P

def restrict (p : Basis (ι ⊕ κ)) : Basis ι := (p.1,fun i => p.2 (.inl i))

theorem smooth_restrict : ContDiff ℝ ∞ (@restrict ι κ) :=
  contDiff_fst.prodMk (contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ (.inl i : ι ⊕ κ)).comp contDiff_snd)

def attach (E : System ι) (hs : ContDiff ℝ ∞ σ) : System (ι ⊕ κ) where
  V := fun p => Sum.elim (E.V (restrict p)) 0
  F := fun p => Sum.elim (E.F (restrict p)) (σ (restrict p))
  velocity := by
    apply contDiff_pi.mpr
    rintro (i|i)
    · exact contDiff_pi.mp (E.velocity.comp smooth_restrict) i
    exact contDiff_const
  force := by
    apply contDiff_pi.mpr
    rintro (i|i)
    · exact contDiff_pi.mp (E.force.comp smooth_restrict) i
    exact contDiff_pi.mp (hs.comp smooth_restrict) i

def addFields (A : ℝ) (b : κ → ℝ → ℝ) (σ : Basis ι → Vec κ)
    (f : Point → Vec ι) (p : Point) : Vec (ι ⊕ κ) :=
  Sum.elim (f p) fun i => integrate A (b i) (fun q => σ (data f q) i) p

theorem rates (hf : Sol E P f) (hs : ContDiff ℝ ∞ σ) (i : κ) :
    Smooth P (fun q => σ (data f q) i) := by
  refine ⟨(contDiff_pi.mp hs i).comp (contDiff_fst.prodMk hf.smooth),fun t x => ?_⟩
  exact congrArg (fun w => σ (t,w) i) (hf.period t x)

theorem extra (hf : Sol E P f) (hs : ContDiff ℝ ∞ σ) (hb : Start P b) (i : κ) (A : ℝ) :
    Smooth P (fun q => addFields A b σ f q (.inr i)) :=
  smooth_integrate A (hb.smooth i) (hb.loop i) (rates hf hs i)

theorem combined (hf : Sol E P f) (hs : ContDiff ℝ ∞ σ) (hb : Start P b) (A : ℝ) :
    Sol (attach E hs) P (addFields A b σ f) := by
  constructor
  · apply contDiff_pi.mpr
    rintro (i|i)
    · exact contDiff_pi.mp hf.smooth i
    exact (extra hf hs hb i A).smooth
  · intro t x
    funext i
    rcases i with i|i
    · exact congrFun (hf.period t x) i
    exact (extra hf hs hb i A).loop t x
  intro p
  funext i
  rcases i with i|i
  · exact congrFun (hf.flow p) i
  let H := fun p => addFields A b σ f p (.inr i)
  change Weaver.rad H p = σ (data f p) i - 0*Weaver.ang H p
  rw [zero_mul,sub_zero]
  exact (AreaWave.value (extra hf hs hb i A).smooth.contDiffAt).unique
    (step (rates hf hs i) (extra hf hs hb i A) p)

omit [Fintype ι] [Fintype κ] in
theorem initialField (f : Point → Vec ι) (σ : Basis ι → Vec κ) (b : κ → ℝ → ℝ)
    (A : ℝ) (i : κ) : trace (addFields A b σ f) A (.inr i) = b i :=
  initial A (b i) (fun q => σ (data f q) i)

omit [Fintype ι] [Fintype κ] in
theorem Approaches.extend {α : Type*} {l : Filter α} {F : α → Point → Vec ι}
    (ha : Approaches l A F f) (σ : Basis ι → Vec κ) (b : κ → ℝ → ℝ) :
    Approaches l A (fun i => addFields A b σ (F i)) (addFields A b σ f) := by
  intro k e he
  filter_upwards [ha k e he] with j hj x i n hn
  rcases i with i|i
  · exact hj x i n hn
  rw [initialField,initialField]
  simp [he.le]

end
end Tidal.Regularity
