import Tidal.Regularity.Observe

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f g u : Point → Vec ι} {n k : ℕ}
  {A B t P e b C x : ℝ}
variable {p v : Point} {K : Set Point} {H : Values ι → ℝ}
  {α : Type*} {l : Filter α} {F : α → Point → Vec ι}

theorem partial_bound (hf : Sol E P f) (hH : ContDiff ℝ ∞ H) (hK : IsCompact K)
    (vs : List Point) :
    ∃ C > (0:ℝ), ∀ g, Sol E P g → ∀ e ∈ Icc (0:ℝ) 1, ∀ p ∈ K,
      Close vs.length p.1 e g f →
      |partials (H ∘ view g) vs p-partials (H ∘ view f) vs p| ≤ C*e := by
  induction vs generalizing ι with
  | nil =>
    obtain ⟨M,hM,h⟩ := local_lipschitz hf hH hK
    refine ⟨M,hM,fun g _ e he p hp hh => ?_⟩
    have hu : ‖g p-f p‖ ≤ e := hh.norm he.1 p.2
    exact (h g p hp (hu.trans he.2)).trans (mul_le_mul_of_nonneg_left hu hM.le)
  | cons v vs ih =>
    obtain ⟨M,hM,h⟩ := ih (prolong hf (0,1)) (smooth_response E v hH)
    refine ⟨M,hM,fun g hg e he p hp hh => ?_⟩
    rw [partials,partials,respond hg hH,respond hf hH]
    exact h _ (prolong hg (0,1)) _ he _ hp ((lift_iff hg hf).mpr hh)

def Approaches (l : Filter α) (A : ℝ) (F : α → Point → Vec ι) (f : Point → Vec ι) :=
  ∀ (k : ℕ) (e : ℝ), 0 < e → ∀ᶠ i in l, Close k A e (F i) f

theorem tolerance (hp : 0 < P) (hf : Sol E P f) (k : ℕ) (A B : ℝ) (he : 0 < e) :
    ∃ b > (0:ℝ), ∀ g, Sol E P g → Close k A b g f →
      ∀ t, |t-A| ≤ B → Close k t e g f := by
  obtain ⟨C,hC,h⟩ := continuous hp hf k A B
  obtain ⟨b,hb,hh⟩ := exists_between (show 0 < min 1 e/C by positivity)
  rw [lt_div_iff₀' hC,lt_min_iff] at hh
  exact ⟨b,hb,fun g hg h₀ t ht => (h g hg b hb.le hh.1 h₀ t ht).relax hh.2.le⟩

theorem Approaches.strip (ha : Approaches l A F f) (hp : 0 < P)
    (hf : Sol E P f) (hF : ∀ᶠ i in l, Sol E P (F i))
    (B : ℝ) (k : ℕ) (he : 0 < e) :
    ∀ᶠ i in l, ∀ t, |t-A| ≤ B → Close k t e (F i) f := by
  obtain ⟨b,hb,h⟩ := tolerance hp hf k A B he
  exact (hF.and (ha k _ hb)).mono fun _ h' => h _ h'.1 h'.2

theorem Approaches.observable (ha : Approaches l A F f) (hp : 0 < P)
    (hf : Sol E P f) (hF : ∀ᶠ i in l, Sol E P (F i))
    (hH : ContDiff ℝ ∞ H) (vs : List Point) (hK : IsCompact K) :
    TendstoUniformlyOn (fun i => partials (H ∘ view (F i)) vs)
      (partials (H ∘ view f) vs) l K := by
  obtain ⟨C,hC,h⟩ := partial_bound hf hH hK vs
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_fst.sub (continuous_const (y := A))).continuousOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨b,hb,hh⟩ := exists_between (show (0:ℝ) < min 1 (ε/C) by positivity)
  rw [lt_min_iff,lt_div_iff₀' hC] at hh
  filter_upwards [hF,ha.strip hp hf hF B vs.length hb] with i hi hs p hp'
  rw [dist_comm,Real.dist_eq]
  exact (h _ hi b ⟨hb.le,hh.1.le⟩ p hp' (hs p.1 (hB p hp'))).trans_lt hh.2

end
end Tidal.Regularity
