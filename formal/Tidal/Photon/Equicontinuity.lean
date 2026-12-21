import Tidal.Photon.Modulus

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Photon
noncomputable section
open scoped NNReal

open Real Turn Tidal.Frame Particle Particle.Sky Liouville Uniqueness Scattering Volterra Optical
open scoped Classical ContDiff
variable {o : Orbit} {t c l m k a b : ℝ} {z w : Space} {g : FinalGauge o c}

variable {X : Film}

theorem all_dial (h : Travel o l) {Q : ℝ → Prop} (hc : IsClosed {u | Q u})
    (he : ∀ t ≥ 0, Q (dial o l t)) (u : unitInterval) : Q u := by
  rcases readings h 0 u with e | ⟨t,ht,hh,_⟩
  · subst u
    exact hc.mem_of_tendsto (dial_clock h).limit ((eventually_ge_atTop 0).mono he)
  exact hh ▸ he t ht

theorem all_momenta (h : Travel o l) (hx : (a,X) ∈ tracks o c l) (u v : unitInterval) :
    (X u).1.1 = (X v).1.1 := by
  suffices ∀ w, (X w).1.1 = (X 0).1.1 from (this u).trans (this v).symm
  intro w
  refine closure_minimal (s := positive o c l) (t := {p : Movie | (p.2 w).1.1 = (p.2 0).1.1})
    ?_ (isClosed_eq (by fun_prop) (by fun_prop)) hx
  rintro ⟨b,Y⟩ ⟨_,z,he⟩
  change (Y w).1.1 = (Y 0).1.1
  rw [launch h he]
  rcases readings h Y w with e | ⟨t,ht,_,hh⟩
  · obtain ⟨g⟩ := exists_gauge h.zero c
    rw [e,landing h g he]
    rfl
  rw [hh,he _ ht]
  rfl

theorem lipschitz (h : Travel o l) (g : FinalGauge o c)
    (hx : (a,X) ∈ tracks o c l) (u v : unitInterval) :
    dist (X u) (X v) ≤ pace g a ((X 0).1.1 0) * l * dist u v := by
  refine closure_minimal (s := positive o c l) (t := {p : Movie |
    dist (p.2 u) (p.2 v) ≤ pace g p.1 ((p.2 0).1.1 0) * l * dist u v})
    ?_ (isClosed_le (by fun_prop)
      (((pace_continuous g).comp (show Continuous (fun p : Movie => (p.1,p.2 0)) by fun_prop)
        |>.mul continuous_const).mul continuous_const)) hx
  rintro ⟨b,Y⟩ ⟨_,z,he⟩
  let K := pace g b ((Y 0).1.1 0) * l
  have hb (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (atDial o l Y s) (atDial o l Y t) ≤ K * dist (dial o l s) (dial o l t) := by
    rw [he _ hs,he _ ht]
    unfold K
    rw [launch h he,Real.dist_eq]
    change _ ≤ pace g b (|b| * z.1.1 0) * l * |horizon o s/l - horizon o t/l|
    rw [← sub_div,abs_div,abs_of_pos h.positive,mul_assoc,mul_div_cancel₀ _ h.positive.ne']
    exact motion_bound h.zero hs ht g b z
  change dist (Y u) (Y v) ≤ K * dist (u:ℝ) (v:ℝ)
  rw [← Volterra.extend_eq,← Volterra.extend_eq Y v]
  have hc := continuous_extend Y
  refine all_dial h (Q := fun y => dist (Volterra.extend Y y) (Volterra.extend Y v) ≤
      K * dist y v) (isClosed_le (hc.dist continuous_const) (by fun_prop)) ?_ u
  intro s hs
  exact all_dial h (Q := fun y => dist (atDial o l Y s) (Volterra.extend Y y) ≤
      K * dist (dial o l s) y) (isClosed_le (continuous_const.dist hc) (by fun_prop))
    (fun t ht => hb s t hs ht) v

end
end Tidal.Photon
