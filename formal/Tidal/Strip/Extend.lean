import Tidal.Strip.Datum

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Strip
noncomputable section
open scoped NNReal

open Bounds
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {f g : α × ℝ → X → ℂ}
variable {s : Scale α} {u v : α → X → ℂ}
variable {ι : Type*} [Fintype ι]

theorem first_over (B : Band α) (X : Type*) [NormedAddCommGroup X]
    (ι : Type*) [Fintype ι] :
    Over (B.space X) (B.space (X × (ι → ℂ))) (fun z => (z.1,z.2.1)) :=
  Scale.comp (f := fun _ z => z.1) (.of_forall fun z => norm_fst_le z.2)

theorem Regular.first (hf : Regular B R f) :
    Regular B (R.prod (realVec ι)) (fun z x => f z x.1) := by
  have hc : Continuous (fun q : ℝ × X × (ι → ℂ) => (q.1,q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  filter_upwards [(first_over B X ι).tends.eventually hf] with z hz
  have hm : MapsTo (fun q : ℝ × X × (ι → ℂ) => (q.1,q.2.1))
      (B.times z.1.1 ×ˢ univ) (B.times z.1.1 ×ˢ univ) := fun _ h => ⟨h.1,mem_univ _⟩
  have hj := hz.joint.comp (x := (z.1.2,z.2))
    (f := fun q : ℝ × X × (ι → ℂ) => (q.1,q.2.1)) hc.continuousWithinAt hm
  exact ⟨hj,hz.diff.comp (f := Prod.fst) z.2 differentiableAt_fst,fun hr => hz.real hr.1⟩

theorem Mild.first (hf : Mild B R f) :
    Mild B (R.prod (realVec ι)) (fun z x => f z x.1) :=
  ⟨hf.1.first,hf.2.pull (first_over B X ι)⟩

theorem Fast.first (hf : Fast B R f) :
    Fast B (R.prod (realVec ι)) (fun z x => f z x.1) :=
  ⟨hf.1.first,hf.2.pull (first_over B X ι)⟩

theorem Mild.coord (j : ι) :
    Mild B (R.prod (realVec ι)) (fun _ y => y.2 j) := by
  apply of_bound
  · let d := (ContinuousLinearMap.proj j (R := ℂ)
      (φ := fun _ => ℂ)).comp (ContinuousLinearMap.snd ℂ X (ι → ℂ))
    exact .of_forall fun _ =>
      ⟨(d.continuous.comp continuous_snd).continuousWithinAt,d.differentiableAt,
        fun hr => hr.2 j⟩
  · refine ⟨0,?_⟩
    filter_upwards [B.scale.small (X × (ι → ℂ)) 0] with z hz
    exact (norm_le_pi_norm (z.2.2) j).trans ((norm_snd_le z.2).trans hz.le)

theorem Band.large (B : Band α) (X : Type*) [NormedAddCommGroup X] (a : ℝ) :
    ∀ᶠ z in (B.space X).l, a ≤ z.1.2 :=
  (B.late.space X).top.eventually (eventually_ge_atTop _)

theorem Fast.small (hf : Fast B R f) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in (B.space X).l, ‖f z.1 z.2‖ ≤ c :=
  (hf.2.tends (B.late.space X)).norm.eventually
    (ge_mem_nhds (by rwa [norm_zero]))

theorem Fast.exp_mild (hf : Fast B R f) :
    Mild B R (fun z x => Complex.exp (f z x)) :=
  Mild.exp hf.1 ⟨1,(hf.small zero_lt_one).mono fun _ h => (Complex.re_le_norm _).trans h⟩

end
end Tidal.Strip
