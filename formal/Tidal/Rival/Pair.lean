import Tidal.Rival.Gap
import Tidal.Rival.Inside
import Tidal.Rival.Steps

open Set Filter Topology Real
namespace Tidal.Rival
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover

structure Pair (R : ℕ) (σ r c b ε x z : ℝ) (i : ℕ) : Prop where
  shared : Agree (i+1) x z
  large : 16 ≤ jump x i
  scale : 1 < m ε ∧ Grid.Protected R (2*Streak.level 1 ε+b) ε x i
  band : ε ∈ Ioo (r*width x i/2) (r*width x i)
  inside : gaussMap^[i+1] x ∈ Ioo (c-r) (c+r)
  edge : Edge σ r i (gaussMap^[i+1] z)

variable {S E : Set ℝ} {f : ℝ → ℝ} {D : ℝ → Set ℝ}
  {K σ r c v : ℝ} {k : ℕ}

theorem anchor (hf : Fiber S f K) (hs : E ⊆ S) (he : 0 < volume E) :
    ∀ P : ℝ → Prop, (∀ᵐ x ∂phase, P x) → ∃ x, P x ∧ Reaches (f '' E) x := by
  intro P hP
  have hA : ∀ x ∈ f '' E, Point x := by
    rintro _ ⟨l,hl,rfl⟩
    exact hf.image _ (hs hl)
  have hh := (ae_restrict_iff' hf.domain).mp
    (hf.pull (hP.and (reaches hA)))
  by_contra! h
  apply he.ne'
  apply measure_mono_null _ (ae_iff.mp hh)
  intro l hl ht
  obtain ⟨hp,hr⟩ := ht (hs hl)
  exact h _ hp (hr (mem_image_of_mem f hl))

/-- Take two base points with different tails in the same small
cylinder, then a single amplitude admitted at both bases. -/
theorem pair (hf : Fiber S f K) (hs : E ⊆ S) (he : 0 < volume E)
    (hd : ∀ l ∈ E, RightFull (D l)) (ho : Streak.Sign σ)
    (hr : r ∈ Ioo (0:ℝ) (1/4096)) (hc : Interior k r c)
    {R : ℕ} (hR : 1 < R) (b : ℝ) (hv : 0 < v) :
    ∃ l ∈ E, ∃ n ∈ E, ∃ ε ∈ D l ∩ D n, ε ∈ Ioo (0:ℝ) v ∧
      ∃ i, Pair R σ r c b ε (f l) (f n) i := by
  obtain ⟨H,hH,hp,t,ht,hu⟩ := uniform he hd
  obtain ⟨x,hx,ha⟩ := anchor hf (hH.trans hs) hp _ (gaps hr hR b)
  have h₁ := ha (c-r) (c+r) (by linarith only [hr.1,hc.1])
    (by linarith only [hr.1,hc.2.1]) (by linarith only [hr.1])
  have h₂ := ha 0 (r/16) le_rfl (by linarith only [hr.2]) (by linarith only [hr.1])
  have h₃ := ha (1-r/16) 1 (by linarith only [hr.2]) le_rfl (by linarith only [hr.1])
  have hw := (tendsto_nhdsWithin_iff.mp (shrinking x)).1.const_mul r
  rw [mul_zero] at hw
  obtain ⟨i,⟨hi,hg⟩,⟨_,⟨l,hl,rfl⟩,hl',hx'⟩,h₂,h₃,hw⟩ := (hx.and_eventually
    (h₁.and (h₂.and (h₃.and (hw.eventually_lt_const (lt_min hv ht)))))).exists
  have hz : ∃ z ∈ f '' H, Agree (i+1) x z ∧ Edge σ r i (gaussMap^[i+1] z) := by
    rcases ho.side i with he|he
    · obtain ⟨z,hz,ha,hb⟩ := h₂
      exact ⟨z,hz,ha,.inl ⟨he,hb.2⟩⟩
    obtain ⟨z,hz,ha,hb⟩ := h₃
    exact ⟨z,hz,ha,.inr ⟨he,hb.1⟩⟩
  obtain ⟨_,⟨n,hn,rfl⟩,hn',hz⟩ := hz
  have hw' := mul_pos hr.1 (width_pos x i)
  obtain ⟨ε,hε,hb⟩ := step (hu l hl) (hu n hn)
    (show r*width x i ∈ Ioo (0:ℝ) t from ⟨hw',hw.trans_le (min_le_right ..)⟩)
  refine ⟨l,hH hl,n,hH hn,ε,hε,
    ⟨(half_pos hw').trans hb.1,hb.2.trans (hw.trans_le (min_le_left ..))⟩,i,
    fun j h => (hl' j h).symm.trans (hn' j h),?_,⟨(hg ε hb).1,(hg ε hb).2 _ (hf.image _ (hs (hH hl))) hl'⟩,?_,hx',hz⟩
  · rwa [← (same hl').2]
  rwa [← (same hl').1]

end
end Tidal.Rival
