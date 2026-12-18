import Tidal.Matrix.Dual

open Set Filter Topology Real
namespace Tidal.Tides
noncomputable section
open Turn Tidal.Frame Residue Pencil
open scoped Classical

/-! The central reduction only needs bounded angular speed. In
particular nothing has been assumed about the rate of change of
the boost or the twist. -/

variable {ι : Type} {s : Scale ι} {r : ι → Polar} {n H D P h z : s.K}

structure Sample {ι : Type} (s : Scale ι) (r : ι → Polar) (n H D P h z : s.K) : Prop where
  valid : ∀ᶠ i in s.u, (r i).valid
  rn : Read s (fun i => (r i).n) n
  rH : Read s (fun i => (r i).H) H
  rD : Read s (fun i => (r i).D) D
  rP : Read s (fun i => (r i).P) P
  rJ : Read s (fun i => (r i).J) 0
  rC : Read s (fun i => (r i).C) 0
  rh : Read s (fun i => (r i).h) h
  rz : Read s (fun i => (r i).ζ) z

def unit {R : Type} [Field R] (h z : R) : Z R := ⟨h,z⟩

namespace Sample
variable (m : Sample s r n H D P h z)
include m

theorem energy : 4*n*(H-n) = P^2+D^2 := by
  have he := (((Read.four s).mul m.rn).mul (m.rH.sub m.rn)).eq
    (((m.rP.pow 2).add (m.rJ.pow 2)).add (m.rD.pow 2))
    (m.valid.mono fun _ hi => hi.2.1)
  simpa using he

theorem unit_sq : h^2+z^2 = 1 :=
  ((m.rh.pow 2).add (m.rz.pow 2)).eq (Read.one _) (m.valid.mono fun _ hi => hi.2.2)

theorem angle : CRead s (fun i => phase (r i)) (unit h z) := ⟨m.rh,m.rz⟩

theorem speed {v : ι → ℝ} (hv : ∀ᶠ i in s.u, |v i| ≤ 1) :
    Read s (fun i => omega (r i) (v i)) (P*z) := by
  obtain ⟨w,hw⟩ := of_bound s hv
  simpa only [mul_zero,sub_self,zero_mul,add_zero] using!
    (m.rP.mul m.rz).add ((m.rC.sub (m.rh.mul m.rJ)).mul hw)

theorem follows {v : ι → ℝ} (hv : ∀ᶠ i in s.u, |v i| ≤ 1) :
    Match (First s) (fun i => jet (r i) (v i))
      (path (cx n) (cx H) (cx D) (cx P) (unit h z) (-ii s.K*cx (P*z)*unit h z)) := by
  have hi : CRead s (fun _ => Complex.I) (ii s.K) := ⟨Read.zero s,Read.one s⟩
  refine ⟨⟨m.rn.cast,?_⟩,⟨m.rH.cast,?_⟩,⟨m.rD.cast,?_⟩,⟨m.rP.cast,?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,⟨m.angle,(hi.neg.mul (m.speed hv).cast).mul m.angle⟩⟩
  · simpa only [map_div₀,map_neg,map_pow,map_ofNat] using! (m.rD.pow 2).neg.half.cast
  · simpa [jet,path,Polar.flow,cst] using! (m.rJ.pow 2).neg.half.cast
  · simpa only [map_mul,map_sub,map_ofNat] using!
      (m.rD.mul (((Read.two s).mul m.rn).sub m.rH)).cast
  · simpa [jet,path,Polar.flow,cst] using! (m.rJ.neg.mul m.rC).cast
  · simpa [jet,path,Polar.flow,cst] using! m.rJ.cast
  · simpa [jet,path,Polar.flow,cst] using! ((m.rP.mul m.rC).sub (m.rn.mul m.rJ)).cast
  · simpa [jet,path,Polar.flow,cst] using! m.rC.cast
  · simpa [jet,path,Polar.flow,cst] using! ((m.rP.mul m.rJ).sub (m.rn.mul m.rC)).cast

end Sample

end
end Tidal.Tides
