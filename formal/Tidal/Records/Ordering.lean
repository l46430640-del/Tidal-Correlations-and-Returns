import Tidal.Records.Frequency

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

theorem occurs (h : Ordered (A ∩ Ici a) R) (n : ℕ) : R n ∈ A ∧ a ≤ R n :=
  show R n ∈ A ∩ Ici a from (by rw [← h.2.2]; exact mem_range_self n)

theorem ordered (h : Window r a A J) (hr : Ordered (A ∩ Ici a) R) :
    Ordered (J ∩ Ici (r.clock a)) (r.clock ∘ R) := by
  have hv (n : ℕ) : r.o.a ≤ R n := h.1.trans (occurs hr n).2
  refine ⟨fun i j hij => r.order (hv i) (hv j) (hr.1 hij),r.late.comp hr.2.1,?_⟩
  ext T
  constructor
  · rintro ⟨n,rfl⟩
    obtain ⟨hi,ha⟩ := occurs hr n
    exact ⟨(h.2 _ ha).mp hi,r.order.monotoneOn h.1 (hv n) ha⟩
  intro ht
  obtain ⟨ha,he⟩ := back h.1 ht.2
  have hh : r.time T ∈ A ∩ Ici a :=
    ⟨(h.2 _ ha).mpr (by rw [he]; exact ht.1),ha⟩
  rw [← hr.2.2] at hh
  obtain ⟨n,hn⟩ := hh
  exact ⟨n,by rw [Function.comp_apply,hn,he]⟩

theorem gauss (h : Match r A F J Z) (hg : GaussRecord A F) : GaussRecord J Z := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.same
  apply forward r
  filter_upwards [hg,(h.sample (Iio 2)).late,eventually_ge_atTop N] with a ha he hn
  obtain ⟨R,hr,hs⟩ := ha
  refine ⟨_,ordered he hr,?_⟩
  have hf : (fun n => Z ((r.clock ∘ R) n)-1) = fun n => F (R n)-1 :=
    funext fun n => congrArg (·-1) (hN _ (hn.trans (occurs hr n).2)).symm
  rwa [hf]

end
end Tidal.Records
