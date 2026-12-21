import Tidal.Singular.Prepared

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Singular
noncomputable section
open scoped NNReal

open Bounds Strip
variable {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {B : Band α} {R : Submodule ℝ X} {e : X}
  {b : α × ℝ → X → Free} {u v : α × ℝ → X → State}

theorem Prepared.forcing (q : Prepared B R b)
    (h : ∀ j, Mild B R (fun z x => u z x j))
    (hv : ∀ j, Mild B R (fun z x => v z x j)) (i : Slot) :
    Fast B R (fun z x => (b z x).rhs (u z x) (v z x) i) := by
  have h2 : Mild B R (fun _ _ => 2) := .const (by simp)
  have hn := q.invn h
  have hm := q.momentum h
  have hs := q.slope h
  have hl := q.lx.add (q.rho.mild.mul (hv .l))
  have hz := q.pol_small h
  have hd := q.curv_small h
  have hp := q.rad.mild.mul ((h .p).pow 2)
  cases i with
  | w =>
    have hx := q.sx.add (q.rho.mild.mul (hv .s))
    exact (((q.rad.mul (hn.pow 2)).mul (hx.sub (hl.mul hs))).add
      ((hz.mul (hn.pow 2)).mul ((hm.pow 2).sub hp))).add
        ((hd.mul (q.speed h)).div (c := 2) (by simp))
  | f => exact q.rho.mul (h .w)
  | d =>
    have h₁ := hd.mild.sub ((h .w).mul ((q.speed h).add q.g))
    have h₂ := (hn.pow 2).mul ((hz.mild.mul ((hm.pow 2).add hp)).add
      (q.rad.mild.mul (hs.pow 2)))
    exact (q.rho.mul (h₁.sub h₂)).div (c := 4) (by simp)
  | l => exact (q.rho.neg.mul hd.mild).div (c := 2) (by simp)
  | m => exact (q.rad.mul hn).mul ((hv .p).sub (hl.mul (h .p)))
  | s => exact q.rho.mul (hv .w)
  | p =>
    have hx := q.mx.add (q.rho.mild.mul (hv .m))
    have hρ : Fast B R (fun z x => (b z x).ρ^2) := by
      simp only [pow_two]; exact q.rho.mul q.rho.mild
    exact (((h2.mul_fast hρ).mul (h .w)).mul (h .p)).add
      ((q.rho.mul hn).mul ((hx.sub (hl.mul hm)).sub ((h2.mul hs).mul hm)))

def diagonal (b : α × ℝ → X → Free) (z : α × ℝ) (x : X) := (b z x).diag

def source (b : α × ℝ → X → Free) (z : α × ℝ) (x : X × State) := (b z x.1).rhs x.2

theorem Prepared.system (q : Prepared B R b)
    (h : ∀ i, Regular B R (fun z x => (b z x).diag i))
    (hs : ∀ i, ∀ᶠ z in (B.space X).l, 0 ≤ ((b z.1 z.2).diag i).re) :
    System B R (diagonal b) (source b) := by
  refine ⟨h,hs,.of_forall fun z => (b z.1 z.2.1).affine z.2.2,?_⟩
  intro j i
  have hu (k : Slot) : Mild B (R.prod (realVec Slot)) (fun _ x => x.2 k) :=
    Mild.coord (R := R) (B := B) k
  have hv (k : Slot) : Mild B (R.prod (realVec Slot)) (fun _ _ => probe j k) :=
    Mild.const (probe_real j k)
  unfold source
  have he := q.first.forcing (u := fun _ x => x.2) (v := fun _ _ => probe j) hu hv i
  exact he

end
end Tidal.Singular
