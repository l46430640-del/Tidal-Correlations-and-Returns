import Tidal.Gauge.Rest

open Set Filter Topology Real
namespace Tidal.Gauge
noncomputable section
open Tidal.Frame Axis Particle Tides Spectral Boost
open scoped Matrix Classical

open Optics
variable {e : Axis → Four} {M U : Mat} {x y z : ℂ} {low : Bool}

theorem map_pol (e : Axis → Four) (M : Mat) (x y z : ℂ) :
    pol ((parity e).mapMatrix M) (parity e x) (parity e y) (parity e z) =
      (parity e).mapMatrix (pol M x y z) := by
  rw [pol,pol,map_smul,map_inv₀,map_mul,map_sub,map_sub,map_mul,map_sub,map_sub,
    map_smul,map_smul,map_one]

theorem star_map (e : Axis → Four) (p : Optics.Star M x y z low) :
    Optics.Star ((parity e).mapMatrix M) (parity e x) (parity e y) (parity e z) low := by
  have hf := (parity e).injective
  refine ⟨?_,⟨hf.ne p.simple.xy,hf.ne p.simple.xz,hf.ne p.simple.yz⟩,
    by simpa only [Optics.order,norm] using p.long, by simpa only [Optics.order,norm] using p.longer⟩
  intro t
  obtain ⟨u,rfl⟩ : ∃ u, t = parity e u := ⟨_,(equiv e t).symm⟩
  rw [eigen_map,p.spectrum,hf.eq_iff,hf.eq_iff,hf.eq_iff]

theorem read_map (e : Axis → Four) (M : Mat) :
    result ((parity e).mapMatrix M) low = result M low := by
  by_cases h : Optics.finite M low
  · obtain ⟨x,y,z,p⟩ := h
    rw [(star_map e p).read,p.read]
    simp only [extract,Optics.gain,Optics.weight,norm,map_pol,unmapped]
  have hn : ¬Optics.finite ((parity e).mapMatrix M) low := by
    rintro ⟨a,b,c,p⟩
    have he : (parity e).mapMatrix ((parity e).mapMatrix M) = M := Matrix.ext fun _ _ => equiv e _
    exact h ⟨_,_,_,he ▸ star_map e p⟩
  rw [result,result,dif_neg hn,dif_neg h]

theorem read_rotate (h : Rotation U) (M : Mat) : result (U*M*Uᵀ) low = result M low := by
  by_cases hp : Optics.finite M low
  · obtain ⟨x,y,z,p⟩ := hp
    rw [(p.similarity h.ortho).read,p.read]
    simp only [extract,Optics.gain,Optics.weight,Optics.rotate h.ortho,power_eq h]
  have hn : ¬Optics.finite (U*M*Uᵀ) low := by
    rintro ⟨a,b,c,p⟩
    exact hp ⟨a,b,c,fun z => (similar h.ortho _ _).symm.trans (p.spectrum z),
      p.simple,p.long,p.longer⟩
  rw [result,result,dif_neg hn,dif_neg hp]

theorem projections (g : Weaver.Metric) (p : Weaver.Point) (h : Ortho e) {v : Velocity}
    (hv : v.unit) (ht : e O = v.atAxis) :
    result (measured g p e) low = result (Vacuum.reading g p v) low := by
  rw [rest_change g p h hv,read_map,read_rotate (rotation h hv ht)]

end
end Tidal.Gauge
