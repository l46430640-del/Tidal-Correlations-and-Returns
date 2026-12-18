import Tidal.Pulse.Inner

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! On a closed arc off the poles, saturation of the angular
variable is exponentially accurate on both incoming and outgoing legs. -/

theorem cone_lower (s θ : ℝ) : |sin θ| ≤ cone s θ := by
  have h := spin_le s θ
  rwa [spin,abs_div,abs_of_pos (cone_pos _ _),div_le_one (cone_pos ..)] at h

theorem rim {s θ d : ℝ} (hd : d = 1 ∨ d = -1) (hs : d*s = |s|) :
    |sin θ| * |tilt s θ-d| ≤ 2*exp (-|s|) := by
  apply (mul_le_mul_of_nonneg_right (cone_lower _ _) (abs_nonneg _)).trans
  rw [← abs_of_pos (cone_pos _ _),← abs_mul,mul_sub,tilt,mul_div_cancel₀ _ (cone_pos _ _).ne',← hs]
  rcases hd with rfl|rfl
  · rw [one_mul,show sinh s-cos θ*cosh s-cone s θ*1 = -(1+cos θ)*exp (-s) by
      rw [← cosh_sub_sinh]; unfold cone; ring,abs_mul,abs_neg,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [cos_le_one θ,neg_one_le_cos θ])
      (exp_pos _).le
  rw [neg_one_mul,neg_neg,show sinh s-cos θ*cosh s-cone s θ*(-1) = (1-cos θ)*exp s by
    rw [← cosh_add_sinh]; unfold cone; ring,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by rw [abs_le]; constructor <;> linarith [cos_le_one θ,neg_one_le_cos θ])
    (exp_pos _).le

theorem axis {a : Train} {t : ℝ} {j : ℕ} (ht : t ∈ leg a j) :
    upperWall a.o t-dir a j*a.o.j t = a.o.R t*exp (-|a.o.s t|) := by
  rw [← along ht,upperWall,Orbit.j]
  rcases (orientation a j).1 with h|h
  · rw [h,one_mul,one_mul,← cosh_sub_sinh]
    ring
  rw [h,neg_one_mul,neg_one_mul,neg_neg,← cosh_add_sinh]
  ring

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ} {C : ℝ}
variable {t θ : ι → ℝ} {δ : ℝ}

theorem read_dir (s : Scale ι) (a : ι → Train) (j : ι → ℕ) :
    ∃ d, Read s (fun i => dir (a i) (j i)) d ∧ (d = 1 ∨ d = -1) := by
  rcases s.u.em (fun i => dir (a i) (j i) = 1) with h|h
  · exact ⟨1,(Read.one s).congr (h.mono fun _ hi => hi.symm),Or.inl rfl⟩
  exact ⟨-1,(Read.one s).neg.congr
    (h.mono fun i hi => ((orientation (a i) (j i)).1.resolve_left hi).symm),Or.inr rfl⟩

theorem compressed {d h z : s.K} (hd : Read s (fun i => dir (a i) (j i)) d)
    (ht : ∀ᶠ i in s.u, t i ∈ leg (a i) (j i)) (hp : 0 < δ)
    (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|)
    (hs : Read s (fun i => exp (-|(a i).o.s (t i)|)) 0)
    (hh : Read s (fun i => (atPoint a t θ i).h) h)
    (hz : Read s (fun i => (atPoint a t θ i).ζ) z) :
    h = d ∧ z = 0 := by
  have hr := ((Read.two s).mul hs).div (Read.const s δ) (Read.nn hp).ne'
  rw [mul_zero,zero_div] at hr
  have he : h = d := hh.same hd (squeezed hr (by
    filter_upwards [ht,ha] with i h₁ h₂
    rw [le_div_iff₀' hp]
    exact (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)).trans
      (rim (orientation _ _).1 (along h₁))))
  have hv := ((hh.pow 2).add (hz.pow 2)).eq (Read.one s) (.of_forall fun _ => angle_unit ..)
  have h1 := (hd.pow 2).eq (Read.one s) (.of_forall fun i => by
    rcases (orientation (a i) (j i)).1 with h|h <;> norm_num [h])
  rw [he,h1,add_eq_left,sq_eq_zero_iff] at hv
  exact ⟨he,hv⟩

end
end Tidal.Pulse
