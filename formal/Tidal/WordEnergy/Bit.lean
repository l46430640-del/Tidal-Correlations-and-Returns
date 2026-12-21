import Tidal.WordEnergy.Drift
import Tidal.WordEnergy.Targets

open Set Filter Topology Metric MeasureTheory
namespace Tidal.WordEnergy
noncomputable section
open scoped NNReal

open Real BianchiIX Entropy
open scoped ENNReal
variable {x y t z : ℝ} {k i m : ℕ}

open Shadow
variable {H r B : ℕ → ℝ} (R : Regular r)

def limits (f : ℕ → ℝ) : Set ℝ :=
  {u | ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (f ∘ k) atTop (𝓝 u)}

structure OneBit (f b : ℕ → ℝ) (u : ℝ) : Prop where
  uniform : ∀ k, f k ∈ Icc (u-b 0+b k) (u+log 2+b 0-b k)
  sharp : ∃ c : ℝ, |c-u| ≤ b 0 ∧ (∀ k, f k ∈ Icc (c-b k) (c+log 2+b k)) ∧
    limits f = Icc c (c+log 2)

theorem translate (hx : Point x) (h : Paired x y) {f g : ℕ → ℝ}
    (hf : ∀ k, f k = g k + residual x k) (hg : Tendsto g atTop (𝓝 t)) :
    limits f = Icc t (t+log 2) := by
  ext u
  constructor
  · rintro ⟨k,hk,hu⟩
    have hq : u-t ∈ Icc (0:ℝ) (log 2) :=
      isClosed_Icc.mem_of_tendsto (hu.sub (hg.comp hk.tendsto_atTop))
        (Eventually.of_forall fun n => by
          simp only [Function.comp_apply,hf,add_sub_cancel_left]; exact interval hx _)
    exact ⟨sub_nonneg.mp hq.1,by linarith only [hq.2]⟩
  · intro hu
    obtain ⟨k,hk,ht⟩ := complete hx h (show u-t ∈ Icc (0:ℝ) (log 2) from
      ⟨sub_nonneg.mpr hu.1,by linarith only [hu.2]⟩)
    refine ⟨k,hk,?_⟩
    have hm := (hg.comp hk.tendsto_atTop).add ht
    rw [add_sub_cancel] at hm
    exact hm.congr (fun n => (hf (k n)).symm)

theorem bit (i : ℕ) (h : Paired (Shadow.phase r i) y) (hH : ∀ j, 0 < H j)
    (he : ∀ j, |log (H (j+1)) - log (H j) - log (gain (Shadow.phase r j))| ≤ B j - B (j+1))
    (hB : ∀ j, 0 ≤ B j) (ht : Tendsto B atTop (𝓝 0)) :
    OneBit (difference R H i) (B ∘ R.enter i) (offset (Shadow.phase r i)) := by
  have hx := valid R i
  obtain ⟨e,he',hb,hb'⟩ := convergence R he hB ht i
  constructor
  · intro k
    have hu := later R he i (Nat.zero_le k)
    have hz : drift R H i 0 = 0 := by simp [drift,Regular.enter,Entropy.sum]
    rw [hz,sub_zero,abs_le] at hu
    obtain ⟨hl,hr⟩ := interval hx k
    rw [separate R hH]
    simp only [Function.comp_apply,Set.mem_Icc]
    constructor <;> linarith only [hu,hl,hr]
  refine ⟨offset (Shadow.phase r i)+e,by rw [add_sub_cancel_left]; exact hb,?_,
    translate hx h (separate R hH i) (he'.const_add _)⟩
  intro k
  have hu := abs_le.mp (hb' k)
  obtain ⟨hl,hr⟩ := interval hx k
  rw [separate R hH]
  simp only [Function.comp_apply,Set.mem_Icc]
  constructor <;> linarith only [hu,hl,hr]

end
end Tidal.WordEnergy
