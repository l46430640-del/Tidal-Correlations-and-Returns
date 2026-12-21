import Tidal.Collar.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Takeoff Realize LocalWave
open scoped ContDiff ENat
variable {a b : Piece} {x A r C : ℝ} {m k : ℕ} {w : Wave}
open Landing Real Tidal.Frame
variable {o : Turn.Orbit} {ν c t θ : ℝ}

def base (o : Turn.Orbit) (ν c t θ : ℝ) : Piece :=
  ⟨original o ν t θ,fun _ => twist o t,fun x => potential o ν c t (θ+ν*x)⟩

theorem angle_deriv (θ ν x : ℝ) :
    HasDerivAt (fun x => θ+ν*x) ν x := by
  simpa using (((hasDerivAt_id' x).const_mul ν).const_add θ)

theorem base_valid (ht : o.a ≤ t) (hv : ν ≠ 0) (c θ x : ℝ) :
    (base o ν c t θ).Valid x := by
  have hp := o.npos ht
  have hc := (cone_pos (o.s t) (θ+ν*x)).ne'
  refine ⟨?_,contDiffAt_const,?_,hp,?_,?_⟩
  · intro j
    cases j <;> simp only [base,original,circle,tilt,cone] <;>
      fun_prop (disch := first | exact hc | exact hp.ne')
  · simp only [base,potential]
    fun_prop
  · have h := ((((angle_deriv θ ν x).cos.const_mul (o.p t)).const_sub
      (2*o.h t)).div_const ν).const_add c
    rw [show (base o ν c t θ).q = fun x => c+(2*o.h t-o.p t*cos (θ+ν*x))/ν from rfl,
      h.deriv]
    simp only [base,original,circle]
    field_simp
  · have he := ((dcone (hasDerivAt_const x (o.s t)) (angle_deriv θ ν x)).log hc).fun_neg
    simp only [Piece.constraint,base,original,circle,deriv_const']
    rw [he.deriv]
    field_simp
    ring

theorem model_jets {κ δ ε : ℝ} {J : Set ℝ} (ht : o.a ≤ t) (hv : ν ≠ 0)
    (h : Local o κ ν c m δ J k t θ r C ε w) (hr : 0 < r) :
    Piece.Full m (trace w (clock o κ t)) (base o ν c t θ) := by
  obtain ⟨q,N,B,hq,hreg,_⟩ := h
  refine trace_full (C := C) (k := k) hreg hr ?_ (.of_forall fun x => base_valid ht hv _ _ x)
  have he : (base o ν c t θ).q 0 = potential o ν c t θ := by simp [base]
  rw [he]
  exact hq.model

end
end Tidal.Collar
