import Tidal.Deadline.Price
import Tidal.Budget.Physical

open Set Filter Topology Real MeasureTheory
namespace Tidal.Deadline
noncomputable section
open BianchiIX Entropy Deviation Crossover
open scoped ENNReal Classical
open Budget (tilt tilt_bounds joint)
open Echo (splitAt)
open Letter (Family phases step)

variable {A C d B η x y p c b ε M L K : ℝ} {a w W : ℕ} {S : Set ℝ}

/-- A slowly increasing part of the spare log precision. -/
def bonus (a : ℕ) := √(log (level a))

theorem bonus_top : Tendsto bonus atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp level_top)

theorem bonus_nonneg (a : ℕ) : 0 ≤ bonus a := sqrt_nonneg _

private theorem spare {q : ℝ} (h : p < q) :
    ∀ᶠ a in atTop, premium p a+bonus a ≤ premium q a := by
  filter_upwards [level_top.eventually (eventually_ge_atTop 4),
    bonus_top.eventually (eventually_ge_atTop (2/(q-p)))] with a ha hb
  have hd := (div_le_iff₀ (sub_pos.mpr h)).mp hb
  have he : bonus a^2 = log (level a) := sq_sqrt (log_nonneg (by linarith))
  unfold premium
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hd (bonus_nonneg a)]

structure Clear (A C d B η x y ε M L : ℝ) (w W : ℕ) : Prop where
  space : w ≤ joint x y
  early : 2*log (m ε)+w ≤ joint x y
  points : Point x ∧ Point y
  agree : Agree (splitAt x y) x y
  precision : M ≤ 2*m ε
  window : ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ splitAt x y →
    ∃ K, Alert.Window A C d B η x y ε K a
  price : ∀ a : ℕ, 2*log (m ε) ≤ a → 0 < rate a
  spare : ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ splitAt x y →
    ∀ z ∈ ({x,y} : Set ℝ), ∀ n J, spend (rate a) (gaussMap^[a] z) n+surcharge J ≤ W*rate a + L + bonus a →
    ∀ r, |r-gaussMap^[a] z| ≤ 8*exp (-M) → Watch.Horizon.Matches (gaussMap^[a] z) r n ∧
      preview (gaussMap^[n] r) = flag (gaussMap^[a+(n+1)] z) ∧
      Follows (gaussMap^[a+(n+1)] z) (gaussMap^[n+1] r) J

theorem Clear.guide (h : Clear A C d B η x y ε M L w W) :
    ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ splitAt x y →
    ∀ z ∈ ({x,y} : Set ℝ), ∀ n J, spend (rate a) (gaussMap^[a] z) n+surcharge J ≤ W*rate a + L →
    ∀ r, |r-gaussMap^[a] z| ≤ 8*exp (-M) → Watch.Horizon.Matches (gaussMap^[a] z) r n ∧
      preview (gaussMap^[n] r) = flag (gaussMap^[a+(n+1)] z) ∧
      Follows (gaussMap^[a+(n+1)] z) (gaussMap^[n+1] r) J :=
  fun a ha hi z hz n J hh => h.spare a ha hi z hz n J
    (hh.trans (le_add_of_nonneg_right (bonus_nonneg a)))

theorem Clear.read (h : Clear A C d B η x y ε M L w W) :
    ∀ a : ℕ, 2*log (m ε) ≤ a → a ≤ splitAt x y →
    ∀ z ∈ ({x,y} : Set ℝ), ∀ n, spend (rate a) (gaussMap^[a] z) n ≤ W*rate a + L →
    ∀ r, |r-gaussMap^[a] z| ≤ 8*exp (-M) → Watch.Horizon.Matches (gaussMap^[a] z) r n ∧
      preview (gaussMap^[n] r) = flag (gaussMap^[a+(n+1)] z) := by
  intro a ha hi z hz n hn r hr
  obtain ⟨hh,hp,_⟩ := h.guide a ha hi z hz n 0 (by simpa [surcharge] using hn) r hr
  exact ⟨hh,hp⟩

theorem Margin.clear (h : Margin p S) (hp : 2 < p) (hc : p+2*W < c)
    (hL : 0 ≤ L) (w : ℕ) (b K : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ x ∈ S, ∀ y ∈ S, Point x → Point y →
    Alert.Ruler A C d B η x y ε K → Clear A C d B η x y ε (Cluster.budget c b ε) L w W := by
  obtain ⟨q,hpq,hq⟩ := exists_between (show p < c-2*W by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((h.and (level_top.eventually (eventually_ge_atTop 4))).and (spare hpq))
  filter_upwards [m_top.eventually (table (hp.trans hpq) (by linarith : q+2*W < c) hL b),
    m_top.eventually (eventually_ge_atTop 5),
    m_top.eventually (Selection.log_dominated 1 (8*K)),
    (tendsto_log_atTop.comp m_top).eventually (eventually_ge_atTop (N:ℝ)),
    (tendsto_log_atTop.comp m_top).eventually (eventually_ge_atTop (w:ℝ))]
    with ε he hm hk hn hw x hx y hy ax ay hr
  rw [pow_one] at hk
  obtain ⟨hi,hu⟩ := Budget.ruler_range hr hk hm
  obtain ⟨_,_,hv⟩ := hr.readings
  have hn' (a : ℕ) (ha : 2*log (m ε) ≤ a) : N ≤ a := by
    change (N:ℝ) ≤ log (m ε) at hn
    exact Nat.cast_le.mp (show (N:ℝ) ≤ a by linarith)
  have hB (a : ℕ) (ha : 2*log (m ε) ≤ a) : 0 < rate a :=
    log_pos (by linarith only [(hN _ (hn' a ha)).1.2])
  have hw' : (w:ℝ) ≤ log (m ε) := hw
  refine ⟨Nat.cast_le.mp (show (w:ℝ) ≤ joint x y by linarith), (add_le_add_right hw _).trans hi,⟨ax,ay⟩,hr.agree,he.1,
    fun a ha hj => ⟨_,hv a ha hj⟩,hB,?_⟩
  intro a ha hb z hz n J hd r hy'
  obtain ⟨ht,hbonus⟩ := hN _ (hn' a ha)
  have hz' : z ∈ S ∧ Point z := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,ax⟩
    exact ⟨hy,ay⟩
  have hs : 0 < tilt (level a) := by linarith only [(tilt_bounds ht.2).1]
  rw [add_comm a (n+1),Function.iterate_add_apply]
  exact protect hs (by linarith only [(tilt_bounds ht.2).2]) (hB a ha) (hz'.2.iter a) (ht.1 _ hz'.1)
    (le_trans (by linarith only [hd,hbonus]) (he.2 a ht.2 (hu a hb))) hy'

variable {δ σ l t : ℝ} {u : Flux.Base} {D U : Set ℝ}

theorem Piece.clear (h : Piece p (Selection.record u l)
    (fun ε => Selection.record u (l+ε)) U) (hp : 2 < p) (hc : p+2*W < c)
    (hL : 0 ≤ L) (w : ℕ) (b : ℝ) (hU : U ⊆ D) (f : Family δ d C σ l t u D)
    (B : ℝ) (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[U] 0, Clear (u 0) C (Data.margin d) B η (Selection.record u l)
      (phases u l D ε) ε (Cluster.budget c b ε) L w W := by
  obtain ⟨S,hx,hy,h⟩ := h
  obtain ⟨K,_,hr⟩ := Alert.ruler f hη B
  have hz := f.selection.law
  obtain ⟨_,hu,_,hv⟩ := hz.toShared.control
  filter_upwards [self_mem_nhdsWithin,hr.filter_mono (nhdsWithin_mono 0 hU),
    (h.clear (A := u 0) (C := C) (d := Data.margin d) (B := B) (η := η) hp hc hL w b K).filter_mono
      (nhdsWithin_mono 0 (hU.trans hz.positive))] with ε he hr hg
  have heq : Selection.record u (l+ε) = phases u l D ε := by simp [phases,step,hU he]
  exact hg _ hx _ (heq ▸ hy ε he) hz.base.typical.1 (hu.point _ (hv ε (hU he))) hr

end
end Tidal.Deadline
