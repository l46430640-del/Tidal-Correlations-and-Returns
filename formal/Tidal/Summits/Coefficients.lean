import Tidal.Summits.Control

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Summits
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}
open Sharp Passage
variable {ι : Type} {s : Scale ι} {b f g l r : ι → ℝ} {x y : s.K}
variable {A : ι → Train} {J : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}

def even (H P : ℝ) := 4*H^2*P^2-(P^2)^2
def odd (H P : ℝ) := H*P^2*P

/-- Both the normal strength and the invariant quotient have quadratic
wall errors at a peak. Their denominators need not admit constant
lower bounds on a typical orbit. -/
theorem powers (e : Epoch s A J C) (p : Anchor s A J m)
    (hw : ∀ᶠ i in s.u, Window (A i) (J i) (T i) C) :
    let B := Sharp.rate s A J T
    Near s B (fun i => (A i).o.e (T i)) (fun i => (start A J i).P^2) (m.P^2) ∧
    Near s B (fun i => Rigidity.a₀ (A i).o (T i))
      (fun i => even (start A J i).H (start A J i).P) (4*m.H^2*m.P^2-(m.P^2)^2) ∧
    Near s B (fun i => cross (A i).o (T i))
      (fun i => odd (start A J i).H (start A J i).P) (m.H*m.P^2*m.P) := by
  obtain ⟨_,_,_,_,_,M⟩ := central_window e p hw (fun _ => 0)
  obtain ⟨hJ,hC⟩ := walls (u := T) hw (.of_forall fun _ => right_mem_uIcc)
  obtain ⟨hH,hP⟩ := frozen e hw
  let B := Sharp.rate s A J T
  have H : Near s B (fun i => (A i).o.h (T i)) (fun i => (A i).H (J i)) m.H :=
    ⟨M.rH,p.H,hH⟩
  have P : Near s B (fun i => (A i).o.p (T i)) (fun i => (start A J i).P) m.P :=
    ⟨M.rP,p.P,hP⟩
  have N := Near.fixed B M.rn
  have K := Near.fixed B (Read.four s)
  have U := Near.joint M.rJ M.rJ hJ hJ
  have V := Near.joint M.rC M.rC hC hC
  have W := Near.joint M.rC M.rJ hC hJ
  have E : Near s B (fun i => (A i).o.e (T i)) (fun i => (start A J i).P^2) (m.P^2) := by
    simpa only [add_zero,Orbit.e,pow_two] using! P.sq.add U
  refine ⟨E,?_,?_⟩
  · have hh := (((K.mul (H.sq.add V)).mul E).sub E.sq).sub
      ((K.mul N).mul ((H.mul U).add (W.mul P)))
    simp only [add_zero,mul_zero,zero_mul,sub_zero] at hh
    convert! hh using 1
    funext i
    change 4*(_^2+_ ^2)*_-_ ^2-4*_ * _ *(_*_+_*_) = _
    simp only [atPoint,pose,Rigidity.wall]
    ring
  have hh := (((H.mul E).sub (N.mul U)).mul P).add (W.mul E)
  simp only [mul_zero,zero_mul,sub_zero,add_zero] at hh
  simpa only [Passage.cross,odd,pow_two] using! hh

end
end Tidal.Summits
