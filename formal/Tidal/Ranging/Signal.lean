import Tidal.Sensor.Ratio

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Ranging
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C t u v d K δ θ x y : ℝ}
variable {s : Scale ℕ}

open Letter Tilt Sharp Spectral
variable {A : ℕ → Train} {J : ℕ → ℕ} {T Θ μ : ℕ → ℝ} {σ : ℕ → ℂ}
  {X : Core s.K} {n D h z : s.K}

/-- A relative change of both characteristic coefficients realizes
the prescribed index exactly, also when the twist is not negligible. -/
theorem scalar (e : Epoch s A J C) (p : View s A J X T Θ h z)
    (ht : ∀ᶠ i in s.u, Window (A i) (J i) (T i) C)
    (m : Sample s (atPoint A T Θ) n X.H D X.P h z) (hz : z ≠ 0)
    (hp : ∀ᶠ i in s.u, 0 ≤ signal (atPoint A T Θ i))
    (ha : ∀ᶠ i in s.u, s.height i ≤ μ i) (hl : ∀ᶠ i in s.u, μ i ≤ rate s A J T i)
    (he : CFast s μ (fun i => σ i-S (atPoint A T Θ i))) :
    (∀ᶠ i in s.u, σ i ≠ 0 ∧ S (atPoint A T Θ i) ≠ 0) ∧
    Fast s μ (fun i => spread (σ i)-Shadow.q (A i).r (J i)) := by
  let f i := atPoint A T Θ i
  let I i := quad (data (f i))
  let L i := cubic (data (f i))
  obtain ⟨ci,cj,_,_,pi⟩ := m.tide p.sweep (v := fun _ => 0) (.of_forall fun _ => by norm_num)
  have hv : 0 < ns (side X.H X.P h z X.β) := ns_pos.mpr (mul_ne_zero (base_ne p.sweep)
    (p.sweep.circle (p.sweep.radius_eq p.unit)).base)
  have pj := Tilt.product_ne hv (third_gap p.sweep p.unit)
  have d := ((CRead.ofNat s 27).mul (cj.pow 2)).div
    ((CRead.ofNat s 4).mul (ci.pow 3)) (mul_ne_zero (by norm_num) (pow_ne_zero _ pi))
  have a := Tilt.same he ha d
  have hd := div_ne_zero (mul_ne_zero (by norm_num : (27:Z s.K) ≠ 0) (pow_ne_zero 2 pj))
    (mul_ne_zero (by norm_num : (4:Z s.K) ≠ 0) (pow_ne_zero 3 pi))
  have hn := (a.nonzero hd).and (d.nonzero hd)
  refine ⟨hn,?_⟩
  let k i := S (f i)/σ i
  have hδ : CFast s μ (fun i => k i-1) := by
    refine CFast.cancel ?_ a hd
    apply he.neg.congr
    filter_upwards [hn] with i hi
    unfold k f
    rw [sub_mul,one_mul,neg_sub,div_mul_cancel₀ _ hi.1]
  have hs {F : ℕ → ℂ} {v : Z s.K} (hF : CRead s F v) :
      CFast s μ (fun i => k i*F i-F i) :=
    (hδ.mul hF).congr (.of_forall fun _ => by ring)
  apply (Sensor.stability e p ht m hz hp ha hl
    (I := fun i => k i*I i) (J := fun i => k i*L i) (hs ci) (hs cj)).2.congr
  filter_upwards [hn,ci.nonzero pi,cj.nonzero pj] with i hi h₁ h₂
  have hk : k i ≠ 0 := div_ne_zero hi.2 hi.1
  have hu : Pencil.index (k i*I i) (k i*L i) = S (f i)/k i := by
    change _ = Pencil.index (I i) (L i)/k i
    unfold Pencil.index
    field_simp
  rw [hu,show S (f i)/k i = σ i from div_div_cancel₀ hi.2]

end
end Tidal.Ranging
