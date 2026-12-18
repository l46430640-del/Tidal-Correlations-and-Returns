import Tidal.Sharp.Calibration
import Tidal.Cost.Intermediate

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {C δ : ℝ}

def total (w : Scan C δ) :=
  let x := origin w.a w.j
  let q := Shadow.q w.a.r w.j
  let r := recover (S w.pose)
  error x w.pose q r + (|r-q| + |discrepancy w.pose q|)

def earlier (w : Scan C δ) := min (w.a.T w.j) (w.a.o.T w.t)

private def charge (w : Scan C δ) :=
  (|w.a.o.s w.t| + log (max 1 (exp (2*earlier w)*total w)))/4

private theorem short {w : Scan C δ} {H : ℝ} (hh : 0 < H)
    (hs : |w.a.o.s w.t| ≤ H/8)
    (he : total w ≤ exp (-(2*(earlier w - |w.a.o.s w.t| - H)))) : |charge w| < H := by
  have hx := le_max_left (1:ℝ) (exp (2*earlier w)*total w)
  have hu : log (max 1 (exp (2*earlier w)*total w)) ≤ 3*H := by
    rw [log_le_iff_le_exp (zero_lt_one.trans_le hx)]
    refine max_le (one_le_exp_iff.mpr (by positivity)) ?_
    apply (mul_le_mul_of_nonneg_left he (exp_pos (2*earlier w)).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  unfold charge
  rw [abs_lt]
  constructor <;> linarith only [log_nonneg hx,abs_nonneg (w.a.o.s w.t),hh,hs,hu]

private theorem unpack {w : Scan C δ} {K : ℝ} (h : |charge w| ≤ K) :
    |w.a.o.s w.t| ≤ 4*K ∧ total w ≤ exp (4*K-2*earlier w) := by
  have hx := le_max_left (1:ℝ) (exp (2*earlier w)*total w)
  have he := (le_abs_self _).trans h
  unfold charge at he
  refine ⟨by linarith only [he,log_nonneg hx],?_⟩
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  apply (le_max_right (1:ℝ) _).trans
  rw [← log_le_iff_le_exp (zero_lt_one.trans_le hx)]
  linarith only [he,abs_nonneg (w.a.o.s w.t)]

/-- The loss relative to twice the earlier area time is only a power
of area time. This includes both readings of the exact Gauss phase. -/
theorem polynomial (C : ℝ) (hd : 0 < δ) :
    ∃ K > 0, ∃ A : ℝ, ∀ w : Scan C δ, A ≤ w.a.T (w.j-1) → event w.pose →
      |w.a.o.s w.t| ≤ K*log (w.a.T w.j) ∧
      total w ≤ exp (K*log (w.a.T w.j) - 2*earlier w) := by
  let L := scans C δ ⊓ 𝓟 {w : Scan C δ | event w.pose}
  have ht : Tendsto (current Scan.a Scan.j) L atTop :=
    (forward (start_top C δ)).mono_left inf_le_left
  have hc : ∃ D > 0, ∀ᶠ w in L, |charge w| ≤ D*log (current Scan.a Scan.j w) := by
    apply Cost.logarithmic (f := charge) ht
    intro s hu hx hT
    have he : ∀ᶠ w : Scan C δ in s.u, event w.pose := (le_principal_iff.mp (hu.trans inf_le_right))
    have hw := he.mp ((scan_window C hd).filter_mono (hu.trans inf_le_left))
    have ep : Epoch s Scan.a Scan.j C := ⟨.of_forall Scan.good,
      (hx.and (Instant.fine_epoch (.of_forall Scan.good) (ht.mono_left hu)).height).mono
        fun _ hi => hi.1.trans hi.2,hT⟩
    obtain ⟨x,m⟩ := ep.base
    obtain ⟨h,z,v⟩ := focus ep m hw Scan.θ
    have hd' := v.brief hd (.of_forall Scan.clear) (v.nonzero he) (by norm_num : (0:ℝ)<1/8)
    obtain ⟨h₁,h₂⟩ := combined (θ := Scan.θ) ep m hw he
    filter_upwards [s.top.eventually (eventually_gt_atTop 0),hd',(h₁.add h₂).estimate]
      with w hh hs h
    exact short (w := w) hh (by rwa [one_div,mul_comm,← div_eq_mul_inv] at hs)
      ((le_abs_self _).trans h)
  obtain ⟨D,hD,h⟩ := hc
  refine ⟨4*D,by positivity,scan_late ?_⟩
  filter_upwards [eventually_inf_principal.mp h] with w hw he
  rw [mul_assoc]
  exact unpack (hw he)

end
end Tidal.Sharp
