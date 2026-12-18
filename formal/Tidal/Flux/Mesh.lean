import Tidal.Flux.Jacobian

open Set Filter Topology Real
namespace Tidal.Flux
noncomputable section
open Turn State MeasureTheory

/-! Discretize lambda time in a set that a solution traverses in
less than one unit. Each of N grids with unit spacing contributes
at most the volume of the target. -/

def Wandering (K : Set State) : Prop :=
  ∀ x ∈ K, ∀ t : ℝ, 1 ≤ t → flow t x ∉ K

variable {K U : Set State} {a c : ℝ}

theorem wandering (hc : 0 < c)
    (h : ∀ x ∈ K, a ≤ x 0 ∧ x 0 < a+c ∧ c ≤ n x) : Wandering K := by
  intro x hx t ht he
  have ht' : 0 ≤ t := by linarith
  obtain ⟨_,hl,hn⟩ := h _ he
  have hf := deriv_compare (f := fun s => c*s) (g := fun s => flow s x 0) ht' fun s hs => by
    refine ⟨_,_,(hasDerivAt_id' s).const_mul c,hasDerivAt_pi.mp (dflow x hs.1) 0,?_⟩
    rw [mul_one]
    refine hn.trans (decreases (f := fun r => n (flow r x)) hs.2 ?_)
    intro r hr
    have hq := radial (dflow x (hs.1.trans hr.1))
    exact ⟨_,hq.hn,by linarith [hq.twist]⟩
  rw [flow_zero] at hf
  linarith only [hf,(h x hx).1,hl,le_mul_of_one_le_right hc.le ht]

theorem Wandering.disjoint (hK : Wandering K) {s t : ℝ} (hs : 0 ≤ s) (hst : s+1 ≤ t) :
    Disjoint (flow s '' K) (flow t '' K) := by
  rw [Set.disjoint_left]
  rintro z ⟨x,hx,he⟩ ⟨y,hy,hz⟩
  have hh : flow (t-s) y = x := by
    apply flow_inj hs
    rw [← flow_add _ hs (by linarith),add_sub_cancel,hz,he]
  exact hK y hy (t-s) (by linarith) (hh.symm ▸ hx)

theorem count_grid (hK : MeasurableSet K) (hw : Wandering K) (hU : MeasurableSet U)
    {r : ℝ} (hr : 0 ≤ r) :
    volume (⋃ k : ℕ, K ∩ flow (k+r) ⁻¹' U) ≤ volume U := by
  let S := fun k : ℕ => K ∩ flow (k+r) ⁻¹' U
  let D := fun k : ℕ => flow (k+r) '' S k
  have hk (k : ℕ) : 0 ≤ (k:ℝ)+r := by positivity
  have hs (k : ℕ) : MeasurableSet (S k) :=
    hK.inter ((differentiable (hk k)).continuous.measurable hU)
  have hd (k : ℕ) : MeasurableSet (D k) := measurable_image (hk k) (hs k)
  have hh {i j : ℕ} (hij : i < j) : Disjoint (D i) (D j) := by
    have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have he' : (i:ℝ)+r+1 ≤ (j:ℝ)+r := by linarith
    exact (hw.disjoint (hk i) he').mono (image_mono inter_subset_left) (image_mono inter_subset_left)
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro i j h
    exact (lt_or_gt_of_ne h).elim (fun z => hh z) (fun z => (hh z).symm)
  have hm : (⋃ k, D k) ⊆ U := iUnion_subset fun _ => image_subset_iff.mpr inter_subset_right
  refine (measure_iUnion_le S).trans ?_
  apply le_trans _ (measure_mono hm)
  rw [measure_iUnion hdis hd]
  exact ENNReal.tsum_le_tsum fun k => (preserves (hk k) (hs k)).ge

def sampled (K U : Set State) (N : ℕ) :=
  ⋃ q : Fin N, ⋃ k : ℕ, K ∩ flow (k+(q.val:ℝ)/N) ⁻¹' U

theorem mesh (hK : MeasurableSet K) (hw : Wandering K) (hU : MeasurableSet U)
    (N : ℕ) : volume (sampled K U N) ≤ N * volume U := by
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (fun q : Fin N =>
    count_grid hK hw hU (by positivity : 0 ≤ (q.val:ℝ)/N))).trans ?_)
  simp [tsum_fintype]

theorem mesh_near {t : ℝ} (ht : 0 ≤ t) {N : ℕ} (hN : 0 < N) :
    ∃ q : Fin N, |(⌊t⌋₊:ℝ)+(q.val:ℝ)/N-t| ≤ 1/N := by
  have hp : 0 < (N:ℝ) := by positivity
  have he := Nat.floor_le ht
  have hl := Nat.lt_floor_add_one t
  let y := (t-⌊t⌋₊)*N
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr he) hp.le
  have hd : y < N := mul_lt_of_lt_one_left hp (by linarith)
  refine ⟨⟨⌊y⌋₊,(Nat.floor_lt hy).mpr hd⟩,?_⟩
  have h1 := Nat.floor_le hy
  have h2 := Nat.lt_floor_add_one y
  change |(⌊t⌋₊:ℝ)+(⌊y⌋₊:ℝ)/N-t| ≤ 1/N
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h1,h2,show y = (t-⌊t⌋₊)*N by rfl]

theorem limit_bound {E : Set State} {B : ENNReal} (U : ℕ → Set State)
    (hU : ∀ N > 0, volume (U N) ≤ B)
    (h : ∀ x ∈ E, ∀ᶠ N : ℕ in atTop, x ∈ U N) : volume E ≤ B := by
  let F (n : ℕ) := ⋂ m ≥ n, U m
  have hs : E ⊆ ⋃ n, F n := by
    intro x hx
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h _ hx)
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr hn⟩
  have hm : Monotone F := fun _ _ h _ hx => mem_iInter₂.mpr
    (fun m h' => mem_iInter₂.mp hx m (h.trans h'))
  apply (measure_mono hs).trans
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show F n ⊆ U (n+1) from
    iInter₂_subset _ (Nat.le_succ n))).trans (hU _ (Nat.succ_pos _))

end
end Tidal.Flux
