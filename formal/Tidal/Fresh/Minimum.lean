import Tidal.Fresh.Local

open Set Filter Topology Real
namespace Tidal.Fresh
noncomputable section
open BianchiIX Entropy MeasureTheory Deviation Crossover
open scoped Classical ENNReal
open Letter (bits)
open Echo (splitAt)
open Watch (time)
open Streak (Near)

open Letter
variable {u v : ℕ → Bool} {p g n a b : ℕ} {η δ x y ε L l : ℝ}
variable {D E : Set ℝ} {F : ℝ → ℝ} {s : ℝ → ℕ}

theorem Transition.mono (h : Transition u v g n a b η δ) (hd : 0 ≤ δ) (hb : b ≤ p) :
    Transition u v g n a p η δ :=
  ⟨h.first,h.lag.trans (by gcongr),fun _ hw => h.bit _ (hb.trans hw),
    fun _ hw => h.length _ (hb.trans hw),fun _ hw => h.alarm _ (hb.trans hw)⟩

def threshold (x L : ℝ) (s : ℝ → ℕ) (n : ℕ) :=
  sInf (s '' Ioc 0 (L / Q x n^2))

theorem threshold_le (h : Near L x y ε) (s : ℝ → ℕ) :
    threshold x L s (splitAt x y) ≤ s ε := by
  apply Nat.sInf_le
  refine mem_image_of_mem _ ⟨h.pos,?_⟩
  rw [le_div_iff₀ (pow_pos (Q_pos ..) _),mul_comm]
  exact h.small h.spec.1

theorem threshold_top (x : ℝ) (hL : 1 ≤ L) (hs : Tendsto s (𝓝[>] 0) atTop) :
    Tendsto (threshold x L s) atTop atTop := by
  have ht := (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (Resolution.denom_top x)
  refine tendsto_atTop.mpr fun N => ?_
  obtain ⟨r,hr,ha⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hs.eventually (eventually_ge_atTop N))
  filter_upwards [(ht.const_div_atTop L).eventually_le_const (show 0 < r from hr)] with m hm
  have hp : 0 < L/Q x m^2 := div_pos (one_pos.trans_le hL) (pow_pos (Q_pos ..) _)
  obtain ⟨z,hz,he⟩ := Nat.sInf_mem ((nonempty_Ioc.mpr hp).image s)
  rw [threshold,← he]
  exact ha (Ioc_subset_Ioc_right hm hz)

def Windows (E D : Set ℝ) (l : ℝ) (s : ℝ → ℕ)
    (q : ℕ → ℝ) (u : ℕ → Bool) (r : ℕ → ℕ)
    (v : E → ℕ → Bool) (t : E → ℕ → ℕ) :=
  ∀ d > 0, ∃ η > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ h : l+ε ∈ E,
    let z : E := ⟨l+ε,h⟩
    Transition u (v z) (Scan.initial u (v z)) (Echo.firstLength r (t z))
      (Streak.trigger q ε) (s ε) η d

def Possible (E : Set ℝ) (F : ℝ → ℝ) (l : ℝ) :=
  ∀ D, MeasurableSet D → RightFull D → ∀ s : ℝ → ℕ, Tendsto s (𝓝[>] 0) atTop →
    ∃ U ⊆ D, MeasurableSet U ∧ RightFull U ∧ U ⊆ Streak.steps E l ∧
      Windows E U l s (Q (F l)) (bits (F l)) (digit (F l))
        (fun z => bits (F z)) (fun z => digit (F z))

theorem possible (h : Echo.Uniform E F) (he : MeasurableSet E) (hf : Measurable F) :
    ∀ᵐ l ∂volume.restrict E, Possible E F l := by
  obtain ⟨_,hw⟩ := Resolution.fiber h he hf
  obtain ⟨L,hL,hc⟩ := Streak.comparison h
  have hb := hw.pull base_ae
  have ht := right_fibres (P := fun _ z => Base (F z)) he (Eventually.of_forall fun _ => hb)
  filter_upwards [ht,hb] with l hl hx
  obtain ⟨hl,A,hm,hp,hA,hy⟩ := hl
  intro D hD hd s hs
  obtain ⟨U,hU,hm',hu,hlaw⟩ := local_law h he hf hl hx (hD.inter hm)
    (Streak.full_inter hd hA) (inter_subset_right.trans hp) (fun _ hε => (hy _ hε.2).1)
    (fun _ hε => (hy _ hε.2).2) (threshold_top (F l) hL hs)
  have hr : U ⊆ Streak.steps E l := fun _ hε =>
    ⟨hp (hU hε).2,(hy _ (hU hε).2).1⟩
  refine ⟨U,hU.trans inter_subset_left,hm',hu,hr,fun d hδ => ?_⟩
  obtain ⟨η,hη,hv⟩ := hlaw d hδ
  refine ⟨η,hη,?_⟩
  filter_upwards [hv,self_mem_nhdsWithin] with ε hv hε ht
  exact hv.mono hδ.le (threshold_le (hc _ hl ε (hr hε).1 ht) s)

end
end Tidal.Fresh
