import Tidal.Passage.Motion
import Tidal.Passage.Ends

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

def measured (a : Train) (i : ℕ) (γ : ℝ → ℝ) :=
  ∫ t in incoming a i..outgoing a i, action a.o (γ t) t

def error (a : Train) (i : ℕ) (δ : ℝ) := 32*err a i+8*small a i/δ+2*lip a i δ

variable {γ : ℝ → ℝ}

theorem regular (ht : o.a ≤ t) (hγ : HasDerivAt γ v t) :
    ContinuousAt (fun u => action o (γ u) u) t := by
  have hc := o.flow t ht
  have he := (o.de ht).continuousAt
  have hv := hc.hp.continuousAt
  have hh := (o.dh ht).continuousAt
  have hz := (dspin hc.hs hγ).continuousAt
  have hg := (dtilt hc.hs hγ).continuousAt
  exact (he.mul (hz.pow 2)).div ((hh.const_mul 2).sub (hv.mul hg)) (gain_pos ht _).ne'

theorem limit (a : Train) (δ : ℝ) : Tendsto (fun i => error a i δ) atTop (𝓝 0) := by
  simpa only [error,mul_zero,zero_div,add_zero] using
    (((vanishing a).const_mul 32).add (((small_limit a).const_mul 8).div_const δ)).add
      ((scale_limit a δ).const_mul 2)

namespace Band
variable (h : Band a i)
include h

theorem measure (hd : 0 < δ) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hs : ∀ t ∈ Icc (incoming a i) (outgoing a i), δ ≤ |sin (γ t)|)
    (hv : ∀ t ∈ Icc (incoming a i) (outgoing a i), ∃ v, HasDerivAt γ v t ∧
      |v| ≤ b* |a.o.p t| * |sin (γ t)|) :
    |measured a i γ - integral (Q a i)| ≤ 32*err a i+4*b+2*lip a i δ := by
  have hc : ContinuousOn (fun t => action a.o (γ t) t) (Icc (incoming a i) (outgoing a i)) := by
    intro t ht
    obtain ⟨_,hv,_⟩ := hv _ ht
    exact (regular (h.between ht).active hv).continuousWithinAt
  let s := incoming a i
  let t := outgoing a i
  let f := fun t => frozen a i (γ t) t
  let z := fun t => level a i (γ t) t
  have hu := variation (g := f) (z := z) (w := 16*err a i+2*b) h.ordered.le hc
    fun u hu => by
      obtain ⟨_,hw,hv⟩ := hv _ hu
      exact (h.between hu).along hw hb hb' hv
  have hw : z t-z s ≤ 2 := by
    linarith only [(abs_le.mp (show |z t| ≤ 1 from level_bound ..)).2,
      (abs_le.mp (show |z s| ≤ 1 from level_bound ..)).1]
  have hp := hu.trans (mul_le_mul_of_nonneg_left hw
    (show 0 ≤ 16*err a i+2*b by have := err_pos a i; positivity))
  have hl : |f s-potential a i (-1)| ≤ lip a i δ := (potential_close a i (level_bound ..)
    (by norm_num : |(-1:ℝ)| ≤ 1)).trans (h.low hd (hs s (left_mem_Icc.mpr h.ordered.le)))
  have hr : |f t-potential a i 1| ≤ lip a i δ := (potential_close a i (level_bound ..)
    (by norm_num : |(1:ℝ)| ≤ 1)).trans (h.high hd (hs t (right_mem_Icc.mpr h.ordered.le)))
  rw [← ideal,abs_le]
  change |measured a i γ - (f t-f s)| ≤ _ at hp
  rw [abs_le] at hl hr hp
  constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,hp.1,hp.2]

theorem moving (hd : 0 < δ) (hb : 2*small a i/δ ≤ 1/2)
    (hs : ∀ t ∈ Icc (incoming a i) (outgoing a i), δ ≤ |sin (γ t)|)
    (hv : Tidal.Data.CausalOn a.o γ (incoming a i) (outgoing a i)) :
    |measured a i γ - integral (Q a i)| ≤ error a i δ := by
  have hp : 0 < small a i := exp_pos _
  refine (h.measure hd (by positivity) hb hs ?_).trans_eq (by unfold error; ring)
  intro t ht
  obtain ⟨v,h₁,h₂⟩ := hv t ht
  refine ⟨v,h₁,(h₂.trans (h.between ht).short).trans ?_⟩
  exact le_trans (by field_simp; exact le_rfl : 2*small a i* |a.o.p t| ≤
    2*small a i/δ* |a.o.p t| * δ) (mul_le_mul_of_nonneg_left (hs t ht) (by positivity))

theorem normal (hd : 0 < δ) (hs : δ ≤ |sin θ|) :
    |impulse a i θ - integral (Q a i)| ≤ 32*err a i+2*lip a i δ := by
  simpa only [mul_zero,add_zero] using! h.measure (γ := fun _ => θ) hd le_rfl
    (by norm_num) (fun _ _ => hs) (fun t _ => ⟨0,hasDerivAt_const t θ,by simp⟩)
end Band

theorem causal_limit {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ι → ℝ → ℝ}
    (hj : Tendsto j l atTop) (hd : 0 < δ)
    (hs : ∀ᶠ m in l, ∀ t ∈ Icc (incoming a (j m)) (outgoing a (j m)), δ ≤ |sin (u m t)|)
    (hv : ∀ᶠ m in l, Tidal.Data.CausalOn a.o (u m) (incoming a (j m)) (outgoing a (j m))) :
    Tendsto (fun m => measured a (j m) (u m)-integral (Q a (j m))) l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := (((small_limit a).const_mul 2).div_const δ)
  rw [mul_zero,zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ((limit a δ).comp hj)
    (.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hj.eventually (bands a),hs,hv,hj.eventually
    (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2))] with m hm hl hr hb
  exact hm.moving hd hb hl hr

end
end Tidal.Passage
