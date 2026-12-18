import Tidal.Taub.Axes

open Set Filter Topology Real
namespace Tidal.Taub
noncomputable section
open Turn Tidal.Frame Tides
open scoped Classical Matrix

namespace Transition
variable {m : Profile} {q k a b : ℝ}

def normalized (a b y : ℝ) := (y/(1-y),(a-y)/(1-y),(b-y)/(1-y))

theorem shapes (e : Transition m q k a b) :
    Tendsto (fun u => normalized a b (m.y u)) atBot (𝓝 (lo q,hi q,mid q)) ∧
    Tendsto (fun u => normalized a b (m.y u)) atTop
      (𝓝 (q/(1-q+q^2), q*(q-1)/(1-q+q^2), (1-q)/(1-q+q^2))) := by
  have h : ∀ y < (1:ℝ), ContinuousAt (normalized a b) y := by
    intro y hy
    have hn := (sub_pos.mpr hy).ne'
    unfold normalized
    fun_prop (disch := assumption)
  have hl : normalized a b (-k) = (lo q,hi q,mid q) := by
    simpa only [normalized,sub_neg_eq_add] using! (ends e.toShape).1
  have hr := (ends e.toShape).2
  change normalized a b k = _ at hr
  rw [← hl,← hr]
  exact ⟨(h _ (by linarith [e.radius] : -k < 1)).tendsto.comp e.coordinate.1,
    (h _ (by linarith [e.small] : k < 1)).tendsto.comp e.coordinate.2⟩

theorem index_limit (e : Transition m q k a b) {l : Filter ℝ} {d : ℝ}
    (h : Tendsto (μ m a b) l (𝓝 (d:ℂ))) :
    Tendsto (fun u => S (m.state u)) l (𝓝 (Cuts.S (d:ℂ))) := by
  have hd : 1+(d:ℂ)*(1+d) ≠ 0 := by
    exact_mod_cast (by nlinarith [sq_nonneg (2*d+1)] : 1+d*(1+d) ≠ 0)
  have hc : ContinuousAt Cuts.S (d:ℂ) := by
    unfold Cuts.S Cuts.value
    fun_prop (disch := first | exact hd | exact pow_ne_zero _ hd)
  apply (hc.tendsto.comp h).congr
  intro u
  rw [e.S_eq]
  exact (Cuts.geometry e.positive (e.gaps.1.trans e.gaps.2) e.sum (e.norm u)).2.2.2.2.2.symm

theorem tides (e : Transition m q k a b) :
    Tendsto (fun u => S (m.state u)) atBot (𝓝 (Ranks.Kasner q:ℂ)) ∧
    Tendsto (fun u => S (m.state u)) atTop (𝓝 (Ranks.Kasner (q-1):ℂ)) := by
  have hl : Cuts.S (q:ℂ) = (Ranks.Kasner q:ℂ) := by
    simp only [Cuts.S,Cuts.value,Ranks.Kasner]
    push_cast
    rw [div_mul_eq_div_div]
    ring
  have hr : Cuts.S ((-q:ℝ):ℂ) = (Ranks.Kasner (q-1):ℂ) := by
    simp only [Cuts.S,Cuts.value,Ranks.Kasner]
    push_cast
    rw [div_mul_eq_div_div]
    ring
  rw [← hl,← hr]
  exact ⟨e.index_limit e.orientation.1,e.index_limit (by rw [Complex.ofReal_neg]; exact e.orientation.2)⟩

end Transition

end
end Tidal.Taub
