import Tidal.Aperture.Trace

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides Panorama
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

def direction (a : Train) (i : ℕ) (t θ : ℝ) :=
  Prism.oriented (dir a i) (tilt (a.o.s t) θ) (spin (a.o.s t) θ)

theorem unit (a : Train) (i : ℕ) (t θ : ℝ) : ‖direction a i t θ‖ = 1 := by
  have hd := Prism.orient a i
  rw [direction,Prism.oriented,norm_mul,Complex.norm_real,Real.norm_eq_abs,hd,one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,one_pow]
  simpa only [sq] using angle_unit (a.o.s t) θ

def pair (k z : ℂ) := (I k z,J k z)
def observed (o : Orbit) (t θ : ℝ) := (Prism.tsq (Prism.point o t θ),Prism.tcu (Prism.point o t θ))

theorem approximation (a : Train) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ i in atTop, ∀ t θ x, Site a i t → Estimate a i x →
      ‖observed a.o t θ - pair (↑(1/x:ℝ)) (direction a i t θ)‖ ≤ D*small a i := by
  let f := fun v => (Prism.tsq v,Prism.tcu v)
  have hf : ContDiff ℝ 1 f := Prism.smooth_sq.prodMk Prism.smooth_cube
  obtain ⟨ε,C,hε,hC,h⟩ := Prism.transfer (isCompact_closedBall (0:Prism.State) 1)
    (f := f) (fun _ _ => hf.contDiffAt)
  have ht := (small_limit a).const_mul 67
  rw [mul_zero] at ht
  refine ⟨C*67,by linarith,?_⟩
  filter_upwards [ht.eventually_le_const hε] with i hi t θ x hs he
  obtain ⟨g,hg,hb⟩ := Prism.locate hs he (angle_unit (a.o.s t) θ) θ
  have hx := zero_lt_one.trans he.large
  have hj : |1/x| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/x)]
    exact ((div_lt_one hx).mpr he.large).le
  have hn : Prism.image g (1/x) (dir a i) ∈ closedBall (0:Prism.State) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using Prism.bounded g hj (Prism.orient a i)
  simp only [Panorama.defect,sub_self,abs_zero,max_self,add_zero] at hb
  have h' := h hn (hb.trans hi)
  have hv : f (Prism.image g (1/x) (dir a i)) = pair (↑(1/x:ℝ)) (direction a i t θ) := by
    obtain ⟨h₁,h₂⟩ := axis (g := g) he.large (by rw [hg]; rfl) (dir a i)
    dsimp only [f]
    rw [h₁,h₂,hg]
    rfl
  rw [hv] at h'
  rw [mul_assoc]
  exact h'.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans hC))

theorem special (ht : o.a ≤ t) (θ : ℝ) :
    S (pose o t θ) = 6*(observed o t θ).2^2/(observed o t θ).1^3 := by
  change _ = Tides.special (Prism.wave (Prism.point o t θ))
  rw [Prism.read_wave ht,units (Complex.ofReal_ne_zero.mpr (Prism.factor_pos ht _).ne')]
  exact (physical_index (pose_valid ht _) (lapse_pos ht _)).symm

end
end Tidal.Aperture
