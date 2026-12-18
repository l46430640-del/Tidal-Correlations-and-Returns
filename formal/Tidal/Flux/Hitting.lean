import Tidal.Flux.Mesh

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! A flux inequality for the set of initial conditions that visit a
coordinate section. The target may be arbitrary, even nonmeasurable.
Only the time derivative at the hit enters this argument. -/

abbrev Screen := Fin 4 → ℝ

def erase (i : Fin 5) (x : State) : Screen := fun j => x (i.succAbove j)
def fill (i : Fin 5) (c : ℝ) (u : Screen) : State := i.insertNth c u
def split (i : Fin 5) : State ≃ᵐ ℝ × Screen :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i

theorem erase_cont (i : Fin 5) : Continuous (erase i) :=
  continuous_pi fun _ => continuous_apply _

theorem split_eq (i : Fin 5) (x : State) : split i x = (x i,erase i x) := rfl

theorem fill_eq (i : Fin 5) (c : ℝ) (u : Screen) : (split i).symm (c,u) = fill i c u := rfl

theorem split_preserves (i : Fin 5) : MeasurePreserving (split i) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ => ℝ) i

def tube (i : Fin 5) (c v : ℝ) (U : Set Screen) (N : ℕ) :=
  split i ⁻¹' (Icc (c-v/N) (c+v/N) ×ˢ U)

variable {i : Fin 5} {c v : ℝ} {K : Set State} {U : Set Screen} {N : ℕ}

theorem tube_meas (hU : MeasurableSet U) (N : ℕ) :
    MeasurableSet (tube i c v U N) :=
  (split i).measurable (measurableSet_Icc.prod hU)

theorem tube_vol (i : Fin 5) (c v : ℝ) (hU : MeasurableSet U) (hN : 0 < N) :
    (N:ENNReal) * volume (tube i c v U N) = ENNReal.ofReal (2*v) * volume U := by
  have hn : 0 < (N:ℝ) := by positivity
  unfold tube
  rw [(split_preserves i).measure_preimage (measurableSet_Icc.prod hU).nullMeasurableSet]
  change (N:ENNReal)*((volume : Measure ℝ).prod volume) _ = _
  rw [Measure.prod_prod,Real.volume_Icc,show c+v/N-(c-v/N) = 2*v/N by ring,
    ENNReal.ofReal_div_of_pos hn,ENNReal.ofReal_natCast,← mul_assoc,
    ENNReal.mul_div_cancel (by positivity) (by simp)]

theorem deriv_local {f : ℝ → ℝ} {t b : ℝ} (hf : HasDerivAt f b t) (hv : |b| < v) :
    ∀ᶠ u in 𝓝 t, |f u-f t| ≤ v * |u-t| := by
  have h := (hf.tendsto_slope.abs.eventually (gt_mem_nhds hv))
  filter_upwards [eventually_nhdsWithin_iff.mp h] with u hu
  rcases eq_or_ne u t with rfl|he
  · simp
  have hh : |slope f t u| < v := hu he
  rw [slope_def_field,abs_div,div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))] at hh
  exact hh.le

def hits (K : Set State) (i : Fin 5) (c v : ℝ) (U : Set Screen) :=
  {x ∈ K | ∃ t ≥ 0, flow t x i = c ∧ |field (flow t x) i| < v ∧ erase i (flow t x) ∈ U}

theorem sampled_eventually {x : State} (hU : IsOpen U) (hx : x ∈ hits K i c v U) :
    ∀ᶠ N : ℕ in atTop, x ∈ sampled K (tube i c v U N) N := by
  obtain ⟨hx,t,ht,hc,hv,he⟩ := hx
  have ho := ((erase_cont i).continuousAt.comp (dflow x ht).continuousAt).eventually (hU.mem_nhds he)
  have hh := deriv_local (hasDerivAt_pi.mp (dflow x ht) i) hv
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (ho.and hh)
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with N hn hn'
  obtain ⟨q,hq⟩ := mesh_near ht hn
  let y := (⌊t⌋₊:ℝ)+(q.val:ℝ)/N
  have hy : dist y t < ε := by rw [Real.dist_eq]; exact hq.trans_lt hn'
  obtain ⟨hu,hf⟩ := h hy
  refine mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨⌊t⌋₊,hx,?_⟩⟩
  change split i (flow y x) ∈ Icc (c-v/N) (c+v/N) ×ˢ U
  rw [split_eq]
  refine ⟨?_,hu⟩
  change |flow y x i-flow t x i| ≤ v * |y-t| at hf
  rw [hc,abs_le] at hf
  have hg : v*|y-t| ≤ v/N := by
    simpa [y,div_eq_mul_inv] using mul_le_mul_of_nonneg_left hq (lt_of_le_of_lt (abs_nonneg _) hv).le
  exact ⟨by linarith,by linarith⟩

theorem flux_open (hK : MeasurableSet K) (hw : Wandering K) (hU : IsOpen U) :
    volume (hits K i c v U) ≤ ENNReal.ofReal (2*v) * volume U := by
  refine limit_bound _ (fun N hn => ?_) (fun _ hx => sampled_eventually hU hx)
  exact (mesh hK hw (tube_meas hU.measurableSet N) N).trans_eq
    (tube_vol i c v hU.measurableSet hn)

theorem flux (hK : MeasurableSet K) (hw : Wandering K) (hv : 0 < v) :
    volume (hits K i c v U) ≤ ENNReal.ofReal (2*v) * volume U := by
  rw [mul_comm,← ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,
    U.measure_eq_iInf_isOpen volume]
  refine le_iInf fun W => le_iInf fun hW => le_iInf fun ho => ?_
  rw [ENNReal.div_le_iff (by positivity) ENNReal.ofReal_ne_top,mul_comm]
  apply le_trans _ (flux_open (i := i) (c := c) hK hw ho)
  apply measure_mono
  rintro x ⟨hx,t,ht,he,hd,hu⟩
  exact ⟨hx,t,ht,he,hd,hW hu⟩

theorem avoid (i : Fin 5) (c : ℝ) (hK : MeasurableSet K) (hw : Wandering K)
    (hU : volume U = 0) :
    ∀ᵐ x ∂volume, x ∈ K → ∀ t ≥ 0, flow t x i = c → erase i (flow t x) ∉ U := by
  have he (N : ℕ) : ∀ᵐ x ∂volume, x ∉ hits K i c (N+1) U := by
    have hu : volume (hits K i c (N+1) U) = 0 :=
      le_zero_iff.mp ((flux hK hw (by positivity)).trans_eq (by rw [hU,mul_zero]))
    simpa [ae_iff] using hu
  filter_upwards [ae_all_iff.mpr he] with x hx hk t ht hc hu
  obtain ⟨m,hm⟩ := exists_nat_gt |field (flow t x) i|
  exact hx m ⟨hk,t,ht,hc,by linarith,hu⟩

theorem localize {P : State → Prop} (h : ∀ K, MeasurableSet K → Wandering K →
    ∀ᵐ x ∂volume, x ∈ K → P x) : ∀ᵐ x ∂volume, P x := by
  let S (a b : ℚ) := {x : State | (a:ℝ) ≤ x 0 ∧ x 0 < a+b ∧ (b:ℝ) ≤ n x}
  have hm (a b : ℚ) : MeasurableSet (S a b) := by
    have h0 : Measurable (fun x : State => x 0) := measurable_pi_apply _
    have hn : Measurable n := (measurable_pi_apply _).exp
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const hn))
  have hh (a b : ℚ) : ∀ᵐ x ∂volume, 0 < (b:ℝ) → x ∈ S a b → P x := by
    by_cases hb : 0 < (b:ℝ)
    · exact (h _ (hm a b) (wandering hb (a := a) (fun _ hx => hx))).mono (fun _ hx _ => hx)
    simp [hb]
  filter_upwards [ae_all_iff.mpr (fun a => ae_all_iff.mpr (hh a))] with x hx
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show 0 < n x from exp_pos _)
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show x 0-b < x 0 by linarith)
  exact hx a b hb ⟨ha'.le,by linarith,hb'.le⟩

theorem section_null (i : Fin 5) (c : ℝ) (hU : volume U = 0) :
    ∀ᵐ x ∂volume, ∀ t ≥ 0, flow t x i = c → erase i (flow t x) ∉ U := by
  exact localize (fun _ hk hw => avoid i c hk hw hU)
end
end Tidal.Flux
