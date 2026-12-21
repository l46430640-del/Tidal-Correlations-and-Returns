import Tidal.Aperture.Angles

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Aperture
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge Passage Tides Panorama
open scoped Classical
variable {a : Train} {i j : ℕ} {t u v w x y b d c k θ δ : ℝ} {o : Orbit}

variable {ι : Type} {l : Filter ι} [l.NeBot] {m : ι → ℕ} {T Θ X : ι → ℝ} {z : ℂ}

omit [l.NeBot] in
theorem measured (hm : Tendsto m l atTop) (ht : ∀ᶠ i in l, Site a (m i) (T i))
    (he : ∀ᶠ i in l, Estimate a (m i) (X i)) (hx : Tendsto (fun i => 1/X i) l (𝓝 k))
    (hz : Tendsto (fun i => direction a (m i) (T i) (Θ i)) l (𝓝 z)) :
    Tendsto (fun i => observed a.o (T i) (Θ i)) l (𝓝 (pair k z)) := by
  obtain ⟨D,_,hd⟩ := approximation a
  have hh := ((small_limit a).comp hm).const_mul D
  rw [mul_zero] at hh
  have h : Tendsto (fun i => observed a.o (T i) (Θ i) -
        pair (↑(1/X i:ℝ)) (direction a (m i) (T i) (Θ i))) l (𝓝 0) := by
    apply squeeze_zero_norm' _ hh
    filter_upwards [hm.eventually hd,ht,he] with i hi hu hv using hi _ _ _ hu hv
  have hc : Continuous (fun p : ℝ × ℂ => pair p.1 p.2) := by unfold pair I J; fun_prop
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using! h.add (hc.continuousAt.tendsto.comp (hx.prodMk_nhds hz))

/-- The phase may move with the sampling site, including points inside
the shrinking region surrounding either pole. -/
theorem trace_limit (hm : Tendsto m l atTop) (ht : ∀ᶠ i in l, Site a (m i) (T i))
    (he : ∀ᶠ i in l, Estimate a (m i) (X i)) (hx : Tendsto (fun i => 1/X i) l (𝓝 k))
    (hz : Tendsto (fun i => direction a (m i) (T i) (Θ i)) l (𝓝 z))
    (hs : k < 1 ∨ z ≠ 1) :
    Tendsto (fun i => S (pose a.o (T i) (Θ i))) l (𝓝 (value k z)) := by
  have h := measured hm ht he hx hz
  have h0 : 0 ≤ k := ge_of_tendsto hx (he.mono fun _ hi =>
    (one_div_pos.mpr (zero_lt_one.trans hi.large)).le)
  have h1 : k ≤ 1 := le_of_tendsto hx (he.mono fun _ hi =>
    ((div_lt_one (zero_lt_one.trans hi.large)).mpr hi.large).le)
  have hn := tendsto_nhds_unique hz.norm
    (tendsto_const_nhds (x := (1:ℝ)) |>.congr fun _ => (unit ..).symm)
  apply (((h.snd_nhds.pow 2).const_mul (6:ℂ)).div (h.fst_nhds.pow 3)
    (pow_ne_zero _ (regular h0 h1 hn hs))).congr'
  filter_upwards [ht] with i hi
  exact (special hi.active _).symm

def speed (q : ℝ) := 2*q/(1+q^2)

theorem speed_eq (a : Train) (i : ℕ) : 1/ratio a i = speed (Q a i) := by
  rw [(Prism.normal_form (one a i)).1,parameter_eq]
  rfl

theorem speed_lt (hx : 1 < x) : speed x < 1 := by
  rw [speed,div_lt_one (by positivity)]
  linarith only [sq_pos_of_pos (sub_pos.mpr hx)]

theorem on_sweep (hm : Tendsto m l atTop) (ht : ∀ᶠ i in l, Site a (m i) (T i))
    (hx : 1 < x) (hp : Tendsto (fun i => Q a (m i)) l (𝓝 x))
    (hz : Tendsto (fun i => direction a (m i) (T i) (Θ i)) l (𝓝 z)) :
    Tendsto (fun i => S (pose a.o (T i) (Θ i))) l (𝓝 (value (speed x) z)) := by
  have hc : Continuous speed := by unfold speed; fun_prop (disch := intro; positivity)
  exact trace_limit hm ht (.of_forall fun i => crossing a (m i))
    ((hc.continuousAt.tendsto.comp hp).congr fun i => (speed_eq a _).symm) hz (.inl (speed_lt hx))

end
end Tidal.Aperture
