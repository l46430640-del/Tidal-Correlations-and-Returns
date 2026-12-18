import Tidal.Stability.Uniform

open Set Filter Topology Real
namespace Tidal.Stability
noncomputable section
open Domain
open scoped Classical ContDiff

/-! Local smoothness on the attained states suffices. In
particular a lapse or orbit length need not be bounded away
from zero uniformly as the singularity is approached. -/

def partials (f : Point → ℝ) : List Point → Point → ℝ
  | [] => f
  | v::vs => partials (Weaver.diff v f) vs

def Good (g : ℝ → Point → ℝ) :=
  Continuous (fun p : ℝ × Point => g p.1 p.2) ∧
  ∀ J : Set ℝ, IsCompact J → ∀ B : ℝ, ∃ K > (0:ℝ),
    ∀ r ∈ J, ∀ s ∈ J, ∀ t, |t| ≤ B → ∀ x, |g s (t,x)-g r (t,x)| ≤ K*|s-r|

def Regular (g : ℝ → Point → ℝ) :=
  ∀ vs, Good (fun r => partials (g r) vs)

variable {ι : Type} [Fintype ι] {A P : ℝ} {E : System ι} {f : ℝ → Point → Vec ι}
  {F : Basis ι → ℝ}

def Natural (f : ℝ → Point → Vec ι) (F : Basis ι → ℝ) :=
  ∀ r p, ContDiffAt ℝ ∞ F (data (f r) p)

theorem Family.good (h : Family E A P f) (ho : Natural f F) :
    Good (fun r => F ∘ data (f r)) := by
  let a (u : ℝ × Point) := data (f u.1) u.2
  have ha : Continuous a := continuous_snd.fst.prodMk h.joint
  constructor
  · change Continuous (F ∘ a)
    exact continuous_iff_continuousAt.mpr fun u =>
      (show ContinuousAt F (a u) from (ho u.1 u.2).continuousAt).comp (ha.continuousAt (x := u))
  intro J hJ B
  obtain ⟨C,hC,hb⟩ := h.uniform J hJ B
  have hs := (hJ.prod (compact (-B) B P)).image ha
  have hl : LocallyLipschitzOn (a '' (J ×ˢ slab (-B) B P)) F := by
    rintro _ ⟨⟨r,p⟩,_,rfl⟩
    obtain ⟨L,S,hS,hu⟩ := ((ho r p).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨L,S,mem_nhdsWithin_of_mem_nhds hS,hu⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hs
  refine ⟨((L:ℝ)+1)*C,by positivity,fun r hr s hs t ht x => ?_⟩
  have mem (u) (hu : u ∈ J) : data (f u) (t,x) ∈ a '' (J ×ˢ slab (-B) B P) := by
    obtain ⟨i,hi,_⟩ := existsUnique_sub_zsmul_mem_Ico h.pos x 0
    rw [zero_add] at hi
    refine ⟨(u,t,x-i • P),⟨hu,abs_le.mp ht,Ico_subset_Icc_self hi⟩,?_⟩
    exact Prod.ext rfl ((h.solve u).period t |>.sub_zsmul_eq i)
  have hu := hL.norm_sub_le (mem s hs) (mem r hr)
  simp only [Real.norm_eq_abs,data,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,
    sub_self,abs_zero,max_eq_right (norm_nonneg _)] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul (by linarith) (hb _ hr _ hs t ht x) (norm_nonneg _) (by positivity))

def response (v : Point) (F : Basis ι → ℝ) (p : Basis (Levels ι)) :=
  fderiv ℝ F (base p) (rate 2 v.1 p)

theorem derivative_eq {g : Point → Vec ι} (h : Sol E P g) (v p : Point)
    (hs : ContDiffAt ℝ ∞ F (data g p)) :
    Weaver.diff v (F ∘ data g) p = response v F (data (jet v g) p) := by
  have hf := h.smooth
  unfold Weaver.diff
  rw [fderiv_comp _ (hs.differentiableAt (by simp)) ((smooth_data hf).differentiable (by simp) p),
    ContinuousLinearMap.comp_apply]
  change fderiv ℝ F _ _ = fderiv ℝ F _ (v.1,D v g p)
  rw [derivative hf]
  unfold data
  rw [(hasFDerivAt_fst.prodMk (hf.differentiable (by simp) p).hasFDerivAt).fderiv]
  rfl

theorem Family.observable (h : Family E A P f) (ho : Natural f F) :
    Regular (fun r => F ∘ data (f r)) := by
  intro vs
  induction vs generalizing ι with
  | nil => exact h.good ho
  | cons v vs ih =>
    have hv : Natural (fun r => jet v (f r)) (response v F) := by
      intro r p
      have he : ContDiffAt ℝ ∞ F (base (data (jet v (f r)) p)) := ho r p
      have hd : ContDiff ℝ ∞ (rate (ι := ι) 2 v.1) :=
        contDiff_const.prodMk ((smooth_layer _).comp contDiff_snd)
      exact ((he.fderiv_right (m := ∞) (by simp)).comp _ smooth_base.contDiffAt).clm_apply hd.contDiffAt
    have hh (r : ℝ) : Weaver.diff v (F ∘ data (f r)) = response v F ∘ data (jet v (f r)) :=
      funext fun p => derivative_eq (h.solve r) v p (ho r p)
    simp only [partials,hh]
    exact ih (h.extend v) hv

end
end Tidal.Stability
