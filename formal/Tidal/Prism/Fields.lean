import Tidal.Prism.Sample
import Tidal.Optics.Power

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

def normal (v : State) : Polar :=
  ⟨v 0,1,v 1,v 2*v 3,v 2*v 4,v 5,v 6,v 7⟩

def rate (v : State) := expansion (normal v)

def reduced (n D k u j C w : ℂ) : Sym ℂ :=
  let e := j^2+u^2
  ⟨2*u-2*C*j+k*(e-3*u^2)*w,
   2*C*u+2*(1-n)*j-3*k*j*u*w,
   D*j,
   2*C*j-2*(1-n)*u+k*(e-3*j^2)*w,
   -D*u,
   k*e*w-2*u*n⟩

def symbol (v : State) := reduced (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (Tides.phase (normal v))
def wave (v : State) : Mat := Tides.phase (normal v) • Matrix.of (symbol v).entry

theorem read_rate (ht : o.a ≤ t) (θ : ℝ) :
    rate (point o t θ) = (o.h t)⁻¹ • expansion (pose o t θ) := by
  have ha := o.hpos ht
  have hb := sqrt_pos.mpr (Surge.positive ht)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rate,normal,expansion,space,gamma,tr,Polar.rates,point,pose] <;> field_simp

theorem scale_symbol {n H D P L C b : ℂ} (hb : b ≠ 0) (hh : H ≠ 0) (w : ℂ) :
    reduced (n/H) (D/H) (b/H) (P/b) (L/b) (C/H) w =
      times ((H*b)⁻¹) (pencil ⟨n,H,D,P,L,C,w⟩) := by
  ext1 <;> simp only [reduced,times,pencil] <;> field_simp

theorem read_symbol (ht : o.a ≤ t) (θ : ℝ) :
    symbol (point o t θ) =
      times (((o.h t:ℂ)*↑√(o.e t))⁻¹) (pencil (data (pose o t θ))) := by
  have ha : (o.h t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (o.hpos ht).ne'
  have hb : (↑√(o.e t):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr (Surge.positive ht)).ne'
  simp [symbol,point,scale_symbol hb ha,pose,data,Rigidity.wall,Tides.phase,normal]

def factor (o : Orbit) (t θ : ℝ) := 4*lapse o t θ^2/(o.h t*√(o.e t))

theorem factor_pos (ht : o.a ≤ t) (θ : ℝ) : 0 < factor o t θ :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos (lapse_pos ht θ)))
    (mul_pos (o.hpos ht) (sqrt_pos.mpr (Surge.positive ht)))

theorem read_wave (ht : o.a ≤ t) (θ : ℝ) :
    wave (point o t θ) = (factor o t θ:ℂ) • observation o t θ := by
  have hl : (lapse o t θ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lapse_pos ht θ).ne'
  rw [wave,read_symbol ht,observation,physical_eq (pose_valid ht _)]
  have h : Tides.phase (normal (point o t θ)) = Tides.phase (pose o t θ) := rfl
  have he (x : ℂ) (m : Sym ℂ) : Matrix.of (times x m).entry = x • Matrix.of m.entry := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h,he,smul_smul,smul_smul]
  congr 1
  simp only [factor,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  field_simp

end
end Tidal.Prism
