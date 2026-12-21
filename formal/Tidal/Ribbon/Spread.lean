import Tidal.Ribbon.Tube

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ribbon
noncomputable section
open scoped NNReal

open Real Turn Flux LongWave
open scoped ENNReal
variable {C L a b d δ t s u T r A p : ℝ} {x y z : State} {U : Set State}
  {v w : Screen} {D : Datum} {K : Set Datum} {m : ℕ}
open Areal

def weight (a r C : ℝ) := a/(2*C)*r*r

theorem spread (h : Bounds a b C) (w : Width a b C r) (hT : 0 ≤ T)
    (hm : MeasurableSet K) (hK : ∀ D ∈ K, Fits a C D) :
    ENNReal.ofReal (weight a r C)*volume K ≤ volume (Areal.tube (fan T) '' pack r K) := by
  let f := Areal.tube (fan T)
  have hd (z) (hz : z ∈ pack r K) :
      HasFDerivAt f (fderiv ℝ f z) z ∧ a/(2*C) ≤ |(fderiv ℝ f z).det| := by
    obtain ⟨ht,hv,hd⟩ := pack_iff.mp hz
    have hf := hK _ hd
    obtain ⟨P,hp,_,he⟩ := tube_deriv ht.1 (fan_deriv (v := drop z) hf.2.1 T)
    change HasStrictFDerivAt f P z at hp
    rw [hp.hasFDerivAt.fderiv]
    exact ⟨hp.hasFDerivAt,by rw [he]; exact jac h w T hv hf⟩
  have hc := one_pos.trans_le h.heat
  have ha := h.speed
  have hr := w.radius
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (pack_measurable r hm)
    (f' := fderiv ℝ f) (fun z hz => (hd z hz).1.hasFDerivWithinAt)
      (no_overlap h w hT hK) (fun _ => 1)
  simp only [setLIntegral_const,one_mul,mul_one] at he
  rw [he,weight,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    mul_assoc,mul_assoc,← pack_volume,← setLIntegral_const]
  exact setLIntegral_mono' (pack_measurable r hm) fun z hz => ENNReal.ofReal_le_ofReal (hd z hz).2

theorem fixed (h : Bounds a b C) (w : Width a b C r) (hl : 1 ≤ L)
    (hd : 16 ≤ δ*L) (hu : δ ≤ 1) (hm : threshold m < b) (hT : L*width m ≤ T)
    (hK : MeasurableSet K) (hk : ∀ D ∈ K, Fits a C D ∧ ¬Balanced δ (launch T D)) :
    ENNReal.ofReal (weight a r C)*volume K ≤ ENNReal.ofReal (2*(cost C L*(1/2)^m)) := by
  have ht := (mul_pos (one_pos.trans_le hl) (width_pos m)).le.trans hT
  refine le_trans (spread h w ht hK fun _ hz => (hk _ hz).1) ?_
  apply le_trans _ (bound (measurable_strip T b) (wander h.mass T) h.heat hl m)
  apply measure_mono
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hs,hv,he⟩ := pack_iff.mp hz
  obtain ⟨hf,hb⟩ := hk _ he
  exact (beginAt h w hv hf T).hit h w hl hd hm hT (Ioo_subset_Icc_self hs)
    (fun ha => hb (original hv.1.le hu ha))

end
end Tidal.Ribbon
