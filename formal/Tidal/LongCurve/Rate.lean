import Tidal.LongCurve.Plenty

open Set Filter Topology Metric MeasureTheory
namespace Tidal.LongCurve
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave Ribbon
open scoped ENNReal
variable {C M B L δ η T t s u R a b ε r : ℝ} {x : State} {v z U D : Datum} {K : Set Datum}
  {k m : ℕ} {o : Orbit}

theorem thin (hk : MeasurableSet K) (hm : 0 < M) (h : (k:ℝ)+3 ≤ η*M)
    (hb : 0 < B) (D : Datum)
    (he : ∀ᶠ T in atTop, volume (misses K δ T) ≤ ENNReal.ofReal (B*exp (-η*T))) :
    ∀ᵐ v ∂volume, Plenty k (fun ε => (v,ε) ∉ loss K D δ M) := by
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((time_top hm).eventually he).and (Ioo_mem_nhdsGT one_pos))
  exact typical_size (measurable_loss _ _ _ hk) hr fun ε hε =>
    direction (hh hε).2 h D hb (hh hε).1

def Select (a b C M : ℝ) (D v : Datum) (ε : ℝ) :=
  ∃ (o : Orbit) (H : ℝ), Generic.Survey o H ∧
    State.chart o 0 = launch (time M ε) (param D v ε) ∧ Entry o a b C

theorem along (hk : MeasurableSet K) (hk' : K ∈ 𝓝 D) (h : Bounds a b C)
    (hf : ∀ z ∈ K, Fits a C z) (k : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ᵐ v ∂volume, Plenty k (Select a b C m D v) := by
  obtain ⟨η,hη,B,hb,he⟩ := exceptional h hk hf
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (((k:ℝ)+3)/η))
  rw [max_lt_iff,div_lt_iff₀' hη] at hm
  have h₂ : 2 ≤ m := by exact_mod_cast hm.1.le
  have hu : 0 < (m:ℝ) := by linarith [hm.1]
  refine ⟨m,h₂,?_⟩
  filter_upwards [thin hk hu hm.2.le hb D he,parameters hu.ne' D] with v hv ht
  have hp : Tendsto (param D v) (𝓝[>] 0) (𝓝 D) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using! (hi.smul_const v).const_add D
  apply (hv.add_ae ht).mono
  filter_upwards [hp.eventually (show ∀ᶠ x in 𝓝 D, x ∈ K from hk'),
    (time_top hu).eventually (entrance h),self_mem_nhdsWithin] with ε hK hr hε hh
  have hw := hf _ hK
  have ha := (mul_pos two_pos h.speed).trans_le hw.1
  have hd : Balanced (driftRate b C) (launch (time m ε) (param D v ε)) := by
    by_contra hn
    exact hh.1 ⟨hK,hn⟩
  obtain ⟨H,hH⟩ := hh.2 hε ha hw.2.1
  obtain ⟨o,h₀,ho⟩ := launched h hw (time m ε)
  exact ⟨o,H,⟨h₀,by rwa [ho]⟩,ho,hr hw hd h₀ ho⟩

theorem select (hd : 0 < D 0) (hn : 0 < D 1) (k : ℕ) :
    ∃ a b C, Bounds a b C ∧ ∃ m : ℕ, 2 ≤ m ∧
      ∀ᵐ v ∂volume, Plenty k (Select a b C m D v) := by
  let r := min (D 0) (D 1)/2
  have hr : 0 < r := half_pos (lt_min hd hn)
  have hp : ∀ z ∈ closedBall D r, 0 < z 0 ∧ 0 < z 1 := by
    intro z hz
    have h (i : Fin 3) : |z i-D i| ≤ r :=
      (norm_le_pi_norm (z-D) i).trans (by rw [← dist_eq_norm]; exact hz)
    have h₀ := (abs_le.mp (h 0)).1
    have h₁ := (abs_le.mp (h 1)).1
    unfold r at h₀ h₁
    constructor <;> linarith [min_le_left (D 0) (D 1),min_le_right (D 0) (D 1)]
  obtain ⟨a,b,C,h,hf⟩ := Ribbon.choose (isCompact_closedBall ..) hp
  exact ⟨a,b,C,h,along measurableSet_closedBall (closedBall_mem_nhds _ hr) h hf k⟩

end
end Tidal.LongCurve
