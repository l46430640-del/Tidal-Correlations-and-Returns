import Tidal.Prism.Fit
import Tidal.Prism.Smooth
import Tidal.Panorama.Windows

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prism
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage
open Zoom (Chart chartAt Rotation Side)
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ r h z M ε : ℝ}
open Panorama Tides Expansion
variable {o : Turn.Orbit} {q : Polar} {g : Rotation}

structure Twin (A B : Three) (W : Mat) (N k y : ℝ) (τ : ℂ) (ε : ℝ) : Prop where
  basis : ∃ c s : ℝ, c^2+s^2 = 1 ∧ ∀ i j,
    ‖W i j - back (c:ℂ) (s:ℂ) (arc N k τ) i j‖ ≤ ε ∧
    |A i j - back c s (triple N y) i j| ≤ ε ∧
    |B i j - back c s (indices N y) i j| ≤ ε
  rates : Matched A (triple N y) (3*ε)
  exponents : Matched B (indices N y) (3*ε)

theorem twin (g : Rotation) (k d : ℝ) (v : State)
    (he : ‖tensors v-tensors (image g k d)‖ ≤ ε) :
    Twin (rate v) (scaled v) (wave v) g.m.N k (d*k*g.m.h/2)
      (oriented d g.m.h g.m.z) ε := by
  have hb (i j : Fin 3) := (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans he)
  have hd : scaled (image g k d) =
      back g.c g.s (indices g.m.N (d*k*g.m.h/2)) := by
    rw [rescale,scaled,rate_image]
    simp [denom,image,mul_comm d]
  simp only [Pi.sub_apply,tensors,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    Real.norm_eq_abs,max_le_iff,hd,wave_image,rate_image] at hb
  have hh : (scaled v).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  exact ⟨⟨_,_,g.unit,hb⟩,fit (hermitian _) g.unit (fun i j => (hb i j).2.1),
    fit hh g.unit (fun i j => (hb i j).2.2)⟩

def Scales (o : Orbit) (t θ : ℝ) : Three := (o.h t)⁻¹ • expansion (pose o t θ)
def Theta (o : Orbit) (t θ : ℝ) : Three :=
  (tr (pose o t θ).rates)⁻¹ • expansion (pose o t θ)
def Weyl (o : Orbit) (t θ : ℝ) : Mat := (factor o t θ:ℂ) • observation o t θ

theorem read_scaled (ht : o.a ≤ t) (θ : ℝ) :
    scaled (point o t θ) = Theta o t θ := by
  have hh := o.hpos ht
  have he := sqrt_pos.mpr (Surge.positive ht)
  rw [scaled,read_rate ht,smul_smul,Theta,← mul_inv]
  congr 2
  simp [denom,point,tr,Polar.rates,pose]
  field_simp
  ring

theorem orient (a : Train) (i : ℕ) : |dir a i| = 1 := by
  rcases (orientation a i).1 with h|h <;> simp [h]

theorem comparison :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {a : Train} {i : ℕ} {x t h z θ b : ℝ},
      Site a i t → Estimate a i x → h^2+z^2 = 1 → defect a i t θ h z ≤ b → b ≤ ε →
      Twin (Scales a.o t θ) (Theta a.o t θ) (Weyl a.o t θ)
        (major x) (1/x) (dir a i*radius x*h) (oriented (dir a i) h z) (C*b) := by
  obtain ⟨ε,C,hε,hC,hb⟩ := transfer (isCompact_closedBall (0:State) 1)
    (fun v hv => smooth v (by simpa [mem_closedBall] using hv))
  refine ⟨ε,C,hε,hC,fun {a i x t h z θ b} f e hu hd hs => ?_⟩
  obtain ⟨g,hg,hg'⟩ := locate f e hu θ
  have hr : |1/x| ≤ 1 := by
    have hx := zero_lt_one.trans e.large
    rw [abs_of_pos (by positivity : 0 < 1/x)]
    exact ((div_lt_one hx).mpr e.large).le
  have hi : image g (1/x) (dir a i) ∈ closedBall (0:State) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact bounded _ hr (orient _ _)
  have hv := hg'.trans hd
  have hc := twin g (1/x) (dir a i) _ ((hb hi (hv.trans hs)).trans
    (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hC)))
  rw [hg,read_rate f.active,read_scaled f.active,read_wave f.active] at hc
  rw [show dir a i*radius x*h = dir a i*(1/x)*h/2 by unfold radius; ring]
  exact hc

end
end Tidal.Prism
