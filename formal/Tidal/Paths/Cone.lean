import Tidal.Paths.Distortion
import Tidal.Paths.Smooth

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Paths
noncomputable section
open scoped NNReal

open Real Weaver Geometry Tidal.Frame AreaWave
open scoped ContDiff Classical

variable {s : Model} {a b c d i j A B t k C N K L M δ : ℝ}
  {T x τ f : ℝ → ℝ}

variable {s : Model}

theorem Short.distance (h : Short A B K δ) (ht : t ∈ Icc A B)
    (hi : i ∈ Icc (start A K δ t) (start A K δ t+δ))
    (hj : j ∈ Icc (start A K δ t) (start A K δ t+δ))
    (hg : Graph s A B M x τ) : dist (i,x i) (t,x j) ≤ (M+1)*lag A K δ t := by
  have he : δ ≤ lag A K δ t := le_mul_of_one_le_right h.width.le
    (one_le_exp_iff.mpr (mul_nonneg h.pos.le (sub_nonneg.mpr ht.1)))
  have hh : 0 ≤ lag A K δ t := h.width.le.trans he
  have hl : dist i j ≤ δ := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith only [hi.1,hi.2,hj.1,hj.2]
  rw [Prod.dist_eq,add_mul,one_mul]
  exact max_le ((h.near ht hi).trans (le_add_of_nonneg_left (mul_nonneg hg.pos.le hh)))
    (((hg.slope _ (h.sub ht hi) _ (h.sub ht hj)).1.trans
      (mul_le_mul_of_nonneg_left (hl.trans he) hg.pos.le)).trans (le_add_of_nonneg_right hh))

theorem Margin.compare (hm : Margin s A B M K L x) (hg : Graph s A B M x τ)
    (h : Short A B K δ) (ht : t ∈ Icc A B)
    (hi : i ∈ Icc (start A K δ t) (start A K δ t+δ))
    {F : Point → ℝ} (hv : Distortion (rectangle A B x) L F) (hf : ∀ p, 0 < F p) :
    F (i,x i) ≤ F (t,smooth A B K δ x t)/factor A K δ t := by
  obtain ⟨j,hj,he⟩ := h.average ht hg.cont.1
  rw [he,le_div_iff₀ (h.factor_pos ht.2)]
  have hh : (i,x i) ∈ rectangle A B x := ⟨h.sub ht hi,mem_image_of_mem _ (h.sub ht hi)⟩
  have hu : (t,x j) ∈ rectangle A B x := ⟨ht,mem_image_of_mem _ (h.sub ht hj)⟩
  have hl : 0 ≤ lag A K δ t := mul_nonneg h.width.le (exp_pos _).le
  have h₁ := mul_le_mul_of_nonneg_left (h.distance ht hi hj hg) hm.rate
  rw [← mul_assoc] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hm.size hl)
  have h₃ := (hv _ hh _ hu).trans (mul_le_mul_of_nonneg_right h₂ (hf _).le)
  unfold factor
  linarith only [h₃]

theorem cone {u v : ℝ} (s : Model) (z : Point)
    (h : (u/speed s z)^2+(v/s.N z)^2 ≤ 1) :
    (s.Bx z*u)^2+v^2 ≤ s.N z^2 := by
  have hn := s.Npos z
  unfold speed at h
  rw [← s.light,div_div_eq_mul_div,mul_comm u,div_pow,div_pow,← add_div] at h
  exact (div_le_one (by positivity)).mp h

theorem fast {u v g : ℝ} (hd : 0 < δ)
    (h : (u/(C/g))^2+(v/(N/g))^2 ≤ δ^2) :
    (u/δ*g/C)^2+(v/δ*g/N)^2 ≤ 1 := by
  rw [show u/δ*g/C = u/(C/g)/δ by rw [div_div_eq_mul_div u C]; ring,
    show v/δ*g/N = v/(N/g)/δ by rw [div_div_eq_mul_div v N]; ring,div_pow (_/(_/_)),div_pow (v/(_/_)),← add_div]
  exact (div_le_one (by positivity)).mpr h

end
end Tidal.Paths
