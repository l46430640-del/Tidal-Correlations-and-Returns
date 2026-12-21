import Tidal.Records.Ordering

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Records
noncomputable section
open scoped NNReal

open Real Weaver Tidal.Frame Geometry Quadrature Replica
open Chronicles Transits Generic
open scoped ContDiff ENat Classical
variable {s : Model} {r : Reference} {x y t T a b E P d C δ τ : ℝ} {G W : World}
  {A J B : Set ℝ} {p : Weaver.Point} {γ ψ F D Z Q : ℝ → ℝ} {R U : ℕ → ℝ}

def First (B : Set ℝ) (u v : ℝ) :=
  u < v ∧ v ∈ B ∧ ∀ t ∈ Ico u v, t ∉ B

theorem first (h : Window r a A J) (ha : a ≤ x) (hf : First A x y) :
    First J (r.clock x) (r.clock y) := by
  have hx := h.1.trans ha
  have hy := hx.trans hf.1.le
  refine ⟨r.order hx hy hf.1,(h.2 _ (ha.trans hf.1.le)).mp hf.2.1,?_⟩
  intro T ht hT
  obtain ⟨hu,he⟩ := back hx ht.1
  exact hf.2.2 _ ⟨hu,(r.order.lt_iff_lt (r.time_mem T) hy).mp
    (by rw [he]; exact ht.2)⟩ ((h.2 _ (ha.trans hu)).mpr (by rwa [he]))

def Flexible (A B : Set ℝ) (F : ℝ → ℝ) :=
  ∀ᶠ t in atTop, ∃ R S : ℕ → ℝ, Ordered (A ∩ Ici t) R ∧
    (∀ n, First B (R n) (S n) ∧ S n < R (n+1)) ∧
    ∀ L : ℕ → ℝ, (∀ n, L n ∈ Icc (R n) (S n)) → Gauss (fun n => F (L n)-1)

theorem flexible (h : Match r A F J Z)
    (he : ∀ᶠ t in atTop, t ∈ completion r.o γ ↔ r.clock t ∈ B)
    (hp : Positioned r.o γ A F) : Flexible J B Z := by
  have hc : Match r (completion r.o γ) F B Z := ⟨he,h.same⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp h.same
  apply forward r
  filter_upwards [h.late,hc.late,hp,eventually_ge_atTop N] with a ha hb hi hn
  obtain ⟨R,S,hr,hs,hl⟩ := hi
  have hu (n : ℕ) := (occurs hr n).2
  have hv (n : ℕ) : r.o.a ≤ S n := (ha.1.trans (hu n)).trans (hs n).1.1.le
  refine ⟨_,r.clock ∘ S,ordered ha hr,fun n =>
    ⟨first hb (hu n) (hs n).1,r.order (hv n) (ha.1.trans (hu _)) (hs n).2⟩,?_⟩
  intro L hL
  have hh (n : ℕ) := back (ha.1.trans (hu n)) (show r.clock (R n) ≤ L n from (hL n).1)
  have hq : (fun n => Z (L n)-1) = fun n => F ((r.time ∘ L) n)-1 := by
    funext n
    rw [Function.comp_apply,hN _ ((hn.trans (hu n)).trans (hh n).1),(hh n).2]
  rw [hq]
  exact hl _ fun n => ⟨(hh n).1,(r.order.le_iff_le (r.time_mem _) (hv n)).mp
    (by rw [(hh n).2]; exact (hL n).2)⟩

end
end Tidal.Records
