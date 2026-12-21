import Tidal.Images.Split

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Images
noncomputable section
open scoped NNReal

open Real Shadow Polarity
open scoped Classical
variable {a : Train} {r g A : ℕ → ℝ} {f : ℝ → ℝ} {P : ℕ → Prop}
  {B : Set ℝ} {ε c u v w x y d m C : ℝ}

structure Histogram (A r : ℕ → ℝ) : Prop where
  top : Tendsto A atTop atTop
  mass : ∀ {u v B}, 1 ≤ u → u < v → Bin u v B →
    Tendsto (fun n => Polarity.all (fun i => r i ∈ B) n/A n) atTop (𝓝 (log v-log u))

def scales (a : Train) (n : ℕ) := log (a.T n)*(6/π^2)

theorem records {J : ℕ → ℕ} (hc : Timing.Chain a x J C) (hp : Data.Tail a.o C)
    (hx : Generic.Standard x) (hr : Faithful a r) : Histogram (scales a) r := by
  have ht := tendsto_log_atTop.comp a.diverges
  have hk : 0 < 6/π^2 := by positivity
  refine ⟨ht.atTop_mul_const hk,?_⟩
  intro u v B hu hv hB
  have hl := (Polarity.area hc hp hx (Pulse.contains a)).limit
    (f := Polarity.all (fun i => r i ∈ B)) fun N h => h.full hr hu hv.le hB.1 hB.2
  have he := hl.comp (Turn.Orbit.sequence_atTop a.chain)
  rw [show 6*(log v-log u)/π^2 = (log v-log u)*(6/π^2) by ring] at he
  have hh := he.div_const (6/π^2)
  rw [mul_div_cancel_right₀ _ hk.ne'] at hh
  simpa only [Function.comp_def,Spike.index,Train.T,scales,div_mul_eq_div_div] using! hh

def Near (r g : ℕ → ℝ) (f : ℝ → ℝ) (B : Set ℝ) (ε : ℝ) :=
  ∀ᶠ i in atTop, r i ∈ B → |g i-f (r i)| ≤ ε

theorem close (h : Histogram A r) (hu : 1 ≤ u) (hv : u < v) (hB : Bin u v B)
    (hf : ContinuousOn f (Icc u v)) (hε : 0 < ε)
    (hg : Near r g f B ε) (hδ : ∀ x ∈ Icc u v, |f x-c| ≤ ε) :
    Good A r g f ε u v B := by
  have hu' := zero_lt_one.trans_le hu
  have hl := sub_pos.mpr (log_lt_log hu' hv)
  have hh := spread (g := g) (c := c) h.top (h.mass hu hv hB)
    (ε := 2*ε) (d := 3*ε*(log v-log u)) (by
      filter_upwards [hg] with i hi hr
      exact (abs_sub_le _ (f (r i)) _).trans (by linarith only [hi hr,hδ _ (hB.2 hr)]))
    (mul_lt_mul_of_pos_right (by linarith) hl)
  filter_upwards [hh] with n hn
  refine (abs_sub_le _ (c*(log v-log u)) _).trans ?_
  rw [abs_sub_comm (c*_)]
  linarith only [hn,local_error hu' hv hf hδ]

end
end Tidal.Images
