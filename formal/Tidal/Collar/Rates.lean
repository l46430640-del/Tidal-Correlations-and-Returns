import Tidal.Collar.Logarithm
import Tidal.Collar.Cancel

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

open Real

def Piece.values (a : Piece) (x : ℝ) : LocalWave.Values
  | .f => a.p .f x
  | .w => a.p .w x
  | .s => deriv (a.p .f) x
  | .m => a.p .M x
  | .p => a.p .F x
  | .l => log (a.p .n x)
  | .d => a.d x

def Piece.U (a : Piece) (A : ℝ) (j : Fin 4) : ℝ → ℝ :=
  let n := a.p .n
  let f := a.p .f
  match j with
  | 0 => a.p .w
  | 1 => fun x => exp (-(A+f x)) * (n x)⁻¹ * a.p .M x
  | 2 => fun x => exp (-A) * ((n x)⁻¹ * deriv f x)
  | 3 => fun x => exp (f x) * (n x)⁻¹ * a.p .F x

theorem Piece.Valid.rates {a : Piece} {x : ℝ} (h : a.Valid x) (A : ℝ) (j : Fin 4) :
    a.U A j x = LocalWave.U A (a.values x) j := by
  fin_cases j <;> simp [U,values,LocalWave.U,LocalWave.amplitude,LocalWave.gradient,
    LocalWave.shear,LocalWave.speed,LocalWave.Z,LocalWave.Y,LocalWave.inverse,
    exp_neg,exp_log h.positive,mul_assoc]

def signal (a : Piece) (A : ℝ) : Singular.Slot ⊕ Option (Fin 4) → ℝ → ℝ
  | .inl j => fun x => a.values x j
  | .inr none => a.q
  | .inr (some j) => a.U A j

abbrev Signal := Singular.Slot ⊕ Option (Fin 4)

def order (k : ℕ) : Signal → ℕ
  | .inl .s => k
  | .inr none => k+2
  | _ => k+1

theorem Close.same {t : α → ℝ} (ht : Bounds.Bounded b.s t) :
    Close b d k (fun i _ => t i) (fun i _ => t i) := by
  refine ⟨Sized.const ht,?_⟩
  refine ⟨_,Bounds.Bounded.const _ (0:ℝ),.of_forall fun i x _ => ?_⟩
  simp only [sub_self,zero_mul]
  exact (Control.const (x := x) (k := k) (w := b.w i) (0:ℝ)).mono (by simp)

structure Matching (b : Window α) (m : ℕ) (A : α → ℝ) (a r : α → Piece)
    : Prop extends Compatible b m a r where
  time : Bounds.Bounded b.s A
  gap : On b (fun i x => -A i ≤ (r i).p .f x ∧ (r i).p .f x ≤ 0)

variable {A : α → ℝ}
namespace Matching

theorem rates (h : Matching b (k+1) A a r)
    (hm : ∀ᶠ i in b.s.l, exp (-A i) ≤ b.w i) (δ : ℝ) (j : Fin 4) :
    Close b (k+1) k (fun i => (spliced b δ a r i).U (A i) j) (fun i => (r i).U (A i) j) := by
  have hc := h.toCompatible
  have hk := Nat.succ_pos k
  have hn := (hc.change_n δ).lower k.le_succ
  have hf := (hc.change_f δ).lower k.le_succ
  have hi := hn.inv hk hc.n.apart
  have ht : Close b (k+1) k (fun i _ => A i) (fun i _ => A i) := Close.same h.time
  fin_cases j
  · exact (hc.change_w δ).lower k.le_succ
  · have he := (ht.add hf).scale (-1)
    simp only [Pi.add_apply,neg_one_mul] at he
    have hz := exp_change he hk (h.gap.mono fun _ hv x hx =>
      by linarith only [(hv x hx).1])
    exact (hz.mul hi).mul (hc.change_M δ)
  · have hf' := (hc.change_f δ).deriv (hc.original.profiles .f).deriv.basic
    exact ((hi.relax k.le_succ).mul hf').fast
      (z := fun i => exp (-A i)) (hm.mono fun _ hu => by rw [abs_of_pos (exp_pos _)]; exact hu)
  · have hy := exp_change hf hk (h.gap.mono fun _ hv x hx => (hv x hx).2)
    exact (hy.mul hi).mul ((hc.change_F δ).lower k.le_succ)

theorem cost (h : Matching b (k+1) A a r)
    (hm : ∀ᶠ i in b.s.l, exp (-A i) ≤ b.w i) (δ : ℝ) (j : Signal) :
    Sized b (Collar.order k j) k ((fun i => signal (spliced b δ a r i) (A i) j) -
      (fun i => signal (r i) (A i) j)) := by
  have hc := h.toCompatible
  rcases j with j|(_|j)
  · cases j with
    | f => exact (hc.change_f δ).diff.lower k.le_succ
    | w => exact (hc.change_w δ).diff.lower k.le_succ
    | s => exact ((hc.change_f δ).deriv (hc.original.profiles .f).deriv.basic).diff
    | m => exact (hc.change_M δ).diff
    | p => exact (hc.change_F δ).diff.lower k.le_succ
    | d => exact (hc.twist δ).diff.lower k.le_succ
    | l => exact log_change ((hc.change_n δ).lower k.le_succ) (Nat.succ_pos _) hc.n
  · exact (hc.potential δ).diff.lower (by omega)
  · exact (h.rates hm δ j).diff

end Matching

end
end Tidal.Collar
