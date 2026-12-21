import Tidal.Prism.Plane

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

/-- The same real rotation diagonalizes both model tensors. -/
def arc (N k τ : ℂ) :=
  ![2*τ*(1-k*τ),τ*(k*τ-2*(1-N)),τ*(k*τ-2*N)]

theorem arc_back {c s : ℂ} (hu : c^2+s^2 = 1) (N k d w : ℂ) :
    let n := N*c^2+(1-N)*s^2
    let D := 2*(2*N-1)*c*s
    w • Matrix.of (reduced n D k d 0 0 w).entry = back c s (arc N k (d*w)) := by
  let τ := d*w
  let b := τ*(k*τ-2)
  have he : arc N k τ = ![2*τ*(1-k*τ),b+2*τ*N,b+2*τ*(1-N)] := by
    funext i
    fin_cases i <;> simp [arc,b] <;> ring
  dsimp only
  rw [show d*w = τ from rfl,he,resolve hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reduced,Sym.entry,b,τ] <;> ring

def oriented (d h z : ℝ) : ℂ := d * (⟨h,z⟩ : ℂ)

theorem wave_image (g : Rotation) (k d : ℝ) :
    wave (image g k d) =
      back (g.c:ℂ) g.s (arc g.m.N k (oriented d g.m.h g.m.z)) := by
  have hu : (g.c:ℂ)^2+(g.s:ℂ)^2 = 1 := by exact_mod_cast g.unit
  simpa [wave,image,symbol,normal,Tides.phase,Rotation.n,Rotation.D,
    g.start.2.1,g.start.2.2,oriented] using
      arc_back hu g.m.N k d (⟨g.m.h,g.m.z⟩ : ℂ)

end
end Tidal.Prism
