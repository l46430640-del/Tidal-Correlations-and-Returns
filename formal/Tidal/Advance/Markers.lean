import Tidal.Location.Calibration

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical

/-! A negative crossing gives the next bit in advance. The two
thresholds also tell whether this pulse will carry a bit at all. -/

theorem early_mono {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    StrictMonoOn (Pencil.hit (R := R)) (Ioi 1) := by
  intro x hx y hy he
  have ha := sub_pos.mpr (show 1 < x from hx)
  have hb := sub_pos.mpr (show 1 < y from hy)
  have h (z : R) (hz : 0 < z-1) :
      Pencil.hit z = -(27/4)*((z-1)⁻¹+2*((z-1)⁻¹)^2+((z-1)⁻¹)^3) := by
    unfold Pencil.hit
    field_simp
    ring
  rw [h _ ha,h _ hb,neg_mul,neg_mul,neg_lt_neg_iff]
  have hv : (y-1)⁻¹ < (x-1)⁻¹ := (inv_lt_inv₀ hb ha).mpr (by linarith)
  gcongr

def announces (x : Core ℝ) (r : Polar) :=
  ((S r).re < -4 ↔ 1/2 < x.r) ∧ ((S r).re < -27 ↔ Flux.cutLevel < x.r) ∧
  (S r).re ≠ -4 ∧ (S r).re ≠ -27

def signals (a : Train) (j : ℕ) (r : Polar) := announces (origin a j) r

variable {ι : Type} {s : Scale ι} {a : ι → Train} {j : ι → ℕ}
    {x : Core s.K} {t θ : ι → ℝ} {h z : s.K}

theorem View.signals (p : View s a j x t θ h z)
    (he : ∀ᶠ i in s.u, passage (atPoint a t θ i)) :
    ∀ᶠ i in s.u, Pulse.signals (a i) (j i) (atPoint a t θ i) := by
  have hr := (p.negative he).2.2
  have hq := p.sweep.ordered
  have hs := one_lt_pow₀ hq (by decide : 2 ≠ 0)
  have h4 := early_mono.lt_iff_lt hs (show (4:s.K) ∈ Ioi 1 by norm_num)
  have h2 := early_mono.lt_iff_lt hs (show (2:s.K) ∈ Ioi 1 by norm_num)
  have h0 := (zero_lt_one.trans hq).le
  have h4' := early_mono.injOn.ne hs (show (4:s.K) ∈ Ioi 1 by norm_num)
    (show x.q^2 ≠ 4 by
      rw [show (4:s.K) = 2^2 by norm_num,Ne, sq_eq_sq₀ h0 (by norm_num)]
      exact p.threshold)
  have h2' := early_mono.injOn.ne hs (show (2:s.K) ∈ Ioi 1 by norm_num) p.level
  have eq4 : Pencil.hit (4:s.K) = -4 := by norm_num [Pencil.hit]
  have eq2 : Pencil.hit (2:s.K) = -27 := by norm_num [Pencil.hit]
  rw [eq4] at h4 h4'
  rw [eq2] at h2 h2'
  have hh : x.q^2 < 4 ↔ x.q < 2 := by
    rw [show (4:s.K) = 2^2 by norm_num,sq_lt_sq₀ h0 (by norm_num)]
  filter_upwards [compare hr (Read.ofNat s 4).neg h4',
    compare hr (Read.ofNat s 27).neg h2',p.live,p.high,
    (hr.sub (Read.ofNat s 4).neg).nonzero (sub_ne_zero.mpr h4'),
    (hr.sub (Read.ofNat s 27).neg).nonzero (sub_ne_zero.mpr h2')] with i h₁ h₂ hl hb h₃ h₄
  exact ⟨h₁.trans (h4.trans (hh.trans hl.symm)),h₂.trans (h2.trans hb.symm),
    sub_ne_zero.mp h₃,sub_ne_zero.mp h₄⟩

theorem markers (C : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) →
      passage w.pose → signals w.a w.j w.pose := by
  apply scan_late
  apply ultra
  intro u hu
  apply Ultrafilter.eventually_imp.mpr
  intro hv
  have hp := (forward (start_top C δ)).mono_left hu
  let s := onScale hp
  obtain ⟨_,ht,_⟩ := Read.top s
  have e : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,.of_forall fun _ => le_rfl,_,ht⟩
  obtain ⟨x,m⟩ := e.base
  have hw := hv.mono fun _ h => (show event _ from .inl h)
  obtain ⟨h,z,p⟩ := focus e m (hw.mp ((scan_window C hd).filter_mono hu)) Scan.θ
  exact p.signals hv

end
end Tidal.Pulse
