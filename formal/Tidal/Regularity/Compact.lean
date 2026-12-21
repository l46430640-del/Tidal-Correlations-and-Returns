import Tidal.Regularity.Extension

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f : Point → Vec ι}
  {A P : ℝ} {α : Type*} {l : Filter α} {F : α → Point → Vec ι} {H : Values ι → ℝ}
  {K : Set Point} {p : Point} {G : α → Weaver.Scalar} {g : Weaver.Scalar}

structure SmoothLimit (l : Filter α) (G : α → Weaver.Scalar) (g : Weaver.Scalar) : Prop where
  smooth : ContDiff ℝ ∞ g
  all : ∀ i, ContDiff ℝ ∞ (G i)
  uniform : ∀ vs, ∀ K, IsCompact K →
    TendstoUniformlyOn (fun i => partials (G i) vs) (partials g vs) l K

theorem Approaches.prolonged (ha : Approaches l A F f)
    (hf : Sol E P f) (hF : ∀ i, Sol E P (F i)) :
    Approaches l A (fun i => lift (F i)) (lift f) :=
  fun k e he => (ha (k+1) e he).mono fun i hi => (lift_iff (hF i) hf).mpr hi

theorem regular (hf : Sol E P f) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (H ∘ view f) :=
  hH.comp (contDiff_id.prodMk hf.smooth)

theorem Approaches.read (ha : Approaches l A F f) (hp : 0 < P)
    (hf : Sol E P f) (hF : ∀ i, Sol E P (F i)) (hH : ContDiff ℝ ∞ H) :
    SmoothLimit l (fun i => H ∘ view (F i)) (H ∘ view f) :=
  ⟨regular hf hH,fun i => regular (hF i) hH,
    fun vs _ hK => ha.observable hp hf (.of_forall hF) hH vs hK⟩

theorem smooth_partials (hs : ContDiff ℝ ∞ g) (vs : List Point) :
    ContDiff ℝ ∞ (partials g vs) := by
  induction vs generalizing g with
  | nil => exact hs
  | cons v vs ih => exact ih (Evolve.diff_smooth hs v)

theorem SmoothLimit.near (h : SmoothLimit l G g) (vs : List Point) (p : Point) :
    Tendsto (fun z : α × Point => partials (G z.1) vs z.2) (l ×ˢ 𝓝 p)
      (𝓝 (partials g vs p)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp (h.uniform vs _
    (isCompact_closedBall p 1)) _ (half_pos hε)
  have hv := ((smooth_partials h.smooth vs).continuous.continuousAt
    (x := p)).tendsto
  filter_upwards [tendsto_fst.eventually hu,tendsto_snd.eventually
    (Metric.closedBall_mem_nhds p zero_lt_one),tendsto_snd.eventually
      (Metric.tendsto_nhds.mp hv _ (half_pos hε))] with z hz hz' hz''
  exact lt_of_le_of_lt (dist_triangle ..) ((add_lt_add
    (by rw [dist_comm]; exact hz _ hz') hz'').trans_eq (add_halves _))

theorem preserve {β : Type*} [TopologicalSpace β] {φ : α → Point → β}
    {ψ : Point → β} {S : Set β} (hK : IsCompact K)
    (h : ∀ p ∈ K, Tendsto (Function.uncurry φ) (l ×ˢ 𝓝 p) (𝓝 (ψ p)))
    (ho : ∀ p ∈ K, S ∈ 𝓝 (ψ p)) :
    ∀ᶠ i in l, ∀ p ∈ K, φ i p ∈ S := by
  have hh : ∀ᶠ z : α × Point in l ×ˢ 𝓝ˢ K, φ z.1 z.2 ∈ S := by
    apply hK.mem_prod_nhdsSet_of_forall
    exact fun p hp => (h p hp).eventually (ho p hp)
  exact eventually_prod_principal_iff.mp (hh.filter_mono
    (Filter.prod_mono le_rfl principal_le_nhdsSet))

end
end Tidal.Regularity
