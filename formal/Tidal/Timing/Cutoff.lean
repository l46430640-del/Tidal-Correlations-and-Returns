import Tidal.Timing.Inverse

open Set Filter Topology Real
namespace Tidal.Timing
noncomputable section
open BianchiIX MeasureTheory Turn Shadow Selection Entropy Watch
open scoped ENNReal Classical

/-! The record visible at a growing cutoff as the perturbation
decreases. Parametrize the admissible cutoffs by the amplitudes
themselves, and also prove the limit in the original level variable. -/

open Crossover

def sL (L : ℝ) := log (log L)
def amplitude (ρ L : ℝ) := (log L)^(-ρ)
def level (ρ ε : ℝ) := exp (exp (m ε/ρ))
def allowed (ρ : ℝ) (D : Set ℝ) := atTop ⊓ 𝓟 (amplitude ρ ⁻¹' D)
def pairedCount (n m : ℕ) := min (n+1) (m+1)

variable {ρ x : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}

theorem scale_top : Tendsto sL atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop

theorem scale_level (ρ ε : ℝ) : sL (level ρ ε) = m ε/ρ := by simp [sL,level]
theorem level_top (hρ : 0 < ρ) :
    Tendsto (level ρ) (𝓝[>] 0) atTop :=
  tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (m_top.atTop_div_const hρ))

theorem at_level (hρ : 0 < ρ) {ε : ℝ} (he : 0 < ε) : amplitude ρ (level ρ ε) = ε := by
  rw [amplitude,level,log_exp,rpow_def_of_pos (exp_pos _),log_exp,m,
    show -log ε/ρ*(-ρ) = log ε by field_simp,exp_log he]

theorem nonempty (hρ : 0 < ρ) (h : Track x Y D) : (allowed ρ D).NeBot := by
  have ht : Tendsto (level ρ) (𝓝[D] 0) (allowed ρ D) := by
    refine tendsto_inf.mpr ⟨(level_top hρ).mono_left (nhdsWithin_mono 0 h.positive),
      tendsto_principal.mpr ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (show amplitude ρ (level ρ ε) ∈ D by rw [at_level hρ (h.positive he)]; exact he)
  have := full_neBot h.full
  exact ht.neBot

theorem restricted_top : Tendsto sL (allowed ρ D) atTop := scale_top.mono_left inf_le_left

theorem move (hρ : 0 < ρ) : Tendsto (amplitude ρ) (allowed ρ D) (𝓝[D] 0) := by
  have he : Tendsto (fun L => exp (-(sL L*ρ))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (scale_top.atTop_mul_const hρ))
  have ht : Tendsto (amplitude ρ) atTop (𝓝 0) := by
    apply he.congr'
    filter_upwards [eventually_gt_atTop 1] with L hL
    rw [amplitude,rpow_def_of_pos (log_pos hL),mul_neg]
    rfl
  refine tendsto_nhdsWithin_iff.mpr ⟨ht.mono_left inf_le_left,?_⟩
  exact Eventually.filter_mono inf_le_right (eventually_mem_set.mpr (mem_principal.mpr (subset_refl _)))

theorem scale_identity (ρ : ℝ) {L : ℝ} (hL : 1 < L) :
    m (amplitude ρ L) = ρ*sL L := by
  rw [m,amplitude,rpow_def_of_pos (log_pos hL),log_exp,sL]
  ring

variable {N M : ℝ → ℕ}

theorem shorter
    (hN : Tendsto (fun L => (N L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)))
    (hM : Tendsto (fun L => (M L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h))) :
    Tendsto (fun L => (pairedCount (N L) (M L):ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) := by
  have ht := (extra restricted_top hN).min (extra restricted_top hM)
  rw [min_self] at ht
  apply ht.congr'
  filter_upwards [restricted_top.eventually (eventually_gt_atTop 0)] with L hl
  rw [pairedCount,Nat.cast_min,min_div_div_right hl.le]

theorem scaled (hρ : 0 < ρ)
    (hN : Tendsto (fun L => (N L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)))
    (hM : Tendsto (fun L => (M L:ℝ)/sL L) (allowed ρ D) (𝓝 (1/h))) :
    Tendsto (fun L => (pairedCount (N L) (M L):ℝ)/horizon (amplitude ρ L))
      (allowed ρ D) (𝓝 (1/ρ)) := by
  have hh := hpos
  have ht := (shorter hN hM).mul_const (h/ρ)
  rw [show 1/h*(h/ρ) = 1/ρ by field_simp] at ht
  apply ht.congr'
  filter_upwards [(eventually_gt_atTop (1:ℝ)).filter_mono
    (show allowed ρ D ≤ atTop from inf_le_left)] with L hL
  rw [horizon,scale_identity ρ hL]
  field_simp

theorem cutoff (hρ : 0 < ρ) (ht : Shared x Y D) {K : ℝ} (hk : 0 ≤ K)
    (hN : ∀ᶠ L in allowed ρ D, Stop K x (sL L) (N L))
    (hM : ∀ᶠ L in allowed ρ D, Stop K (Y (amplitude ρ L)) (sL L) (M L)) :
    Tendsto (fun L => ((N L+1:ℕ):ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    Tendsto (fun L => ((M L+1:ℕ):ℝ)/sL L) (allowed ρ D) (𝓝 (1/h)) ∧
    (1 < ρ → ∀ᶠ L in allowed ρ D, Bits x (Y (amplitude ρ L)) (pairedCount (N L) (M L))) ∧
    Tendsto (fun L => fraction x (Y (amplitude ρ L)) (pairedCount (N L) (M L)))
      (allowed ρ D) (𝓝 (max (1-ρ) 0 / 2)) := by
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  have hz : ∀ᶠ L in allowed ρ D, Y (amplitude ρ L) ∈ S :=
    (show ∀ᶠ L in allowed ρ D, amplitude ρ L ∈ D from
      (move hρ).eventually self_mem_nhdsWithin).mono fun _ hl => hy _ hl
  have h1 := proportion hr (Z := fun _ => x) (Eventually.of_forall fun _ => hx) hk
    restricted_top hN
  have h2 := proportion hr hz hk restricted_top hM
  have he := scaled hρ h1 h2
  refine ⟨extra restricted_top h1,extra restricted_top h2,fun h3 =>
    ht.initial (move hρ) he ((div_lt_one hρ).mpr h3),?_⟩
  simpa only [one_div,inv_inv] using ht.running (move hρ) he (one_div_pos.mpr hρ)

end
end Tidal.Timing
