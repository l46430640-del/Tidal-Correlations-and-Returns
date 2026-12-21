import Tidal.Latitude.Kasner
import Tidal.Polarity.Readings

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {r f : ℕ → ℝ} {s : Scale ℕ} {n : ℕ}

/-- Error on the exponential scale of the present zero. -/
def Rapid (a : Train) (f : ℕ → ℝ) :=
  ∃ c > 0, ∀ᶠ i in atTop, |f i| ≤ exp (-(c*a.T i))

def Accurate (a : Train) (r : ℕ → ℝ) := Rapid a (fun i => r i-q a.r i)

theorem Rapid.limit (hf : Rapid a f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := hf
  exact squeeze_zero_norm' (by simpa only [norm_eq_abs] using! h)
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (a.diverges.const_mul_atTop hc)))

theorem Accurate.limit (hr : Accurate a r) : Tendsto (fun i => r i-q a.r i) atTop (𝓝 0) :=
  Rapid.limit hr

theorem Accurate.faithful (hr : Accurate a r) : Polarity.Faithful a r :=
  Polarity.faithful hr.limit

abbrev Start (s : Scale ℕ) (a : Train) (C : ℝ) :=
  Epoch s (fun _ => a) id C

theorem initial (ha : Controlled a C) (U : Ultrafilter ℕ) (hu : ↑U ≤ (atTop : Filter ℕ)) :
    Start ⟨U,a.T,a.diverges.mono_left hu⟩ a C :=
  let ⟨_,ht,_⟩ := Read.top (⟨U,a.T,a.diverges.mono_left hu⟩ : Scale ℕ)
  ⟨.of_forall fun _ => ha,.of_forall fun _ => le_rfl,_,ht⟩

theorem by_start (ha : Controlled a C) {f : ℕ → ℝ}
    (h : ∀ s : Scale ℕ, (↑s.u : Filter ℕ) ≤ atTop → Start s a C → Read s f 0) :
    Rapid a f := uniform a.diverges fun u hu => h _ hu (initial ha u hu)

theorem Accurate.read (hr : Accurate a r) (hu : ↑s.u ≤ (atTop : Filter ℕ))
    (e : Start s a C) {x : s.K} (hx : Read s (fun i => q a.r (i+n)) x) :
    Read s (fun i => r (i+n)) x := by
  obtain ⟨c,hc,h⟩ := hr
  have hb := tiny (s := s) hc (f := fun i => c*a.T (i+n))
    ((later_epoch e n).height.mono fun _ hi => mul_le_mul_of_nonneg_left hi hc.le)
  exact hx.adjust hb (((tendsto_add_atTop_nat n).mono_left hu).eventually h)

theorem Accurate.positive (hr : Accurate a r) (ha : Controlled a C) : ∀ᶠ i in atTop, 1 < r i := by
  apply ultra
  intro u hu
  have e := initial ha u hu
  obtain ⟨_,m⟩ := e.base
  exact (Read.one _).lt (hr.read hu e (n := 0) (m.shadow e)) m.sweep.ordered

theorem Accurate.iterate (hr : Accurate a r) (ha : Controlled a C) (n : ℕ) :
    Rapid a (fun i => advance^[n] (r i)-r (i+n)) := by
  apply by_start ha
  intro s hu e
  suffices ∃ x, Read s (fun i => advance^[n] (r i)) x ∧ Read s (fun i => q a.r (i+n)) x by
    obtain ⟨x,hx,hy⟩ := this
    exact hx.eq_of_sub (hr.read hu e hy) rfl
  induction n with
  | zero =>
    obtain ⟨_,m⟩ := e.base
    exact ⟨_,hr.read hu e (n := 0) (m.shadow e),m.shadow e⟩
  | succ n ih =>
    obtain ⟨_,hx,hy⟩ := ih
    have hn := later_epoch e n
    obtain ⟨m,hm⟩ := hn.base
    have hh := hy.only (hm.shadow hn)
    subst_vars
    exact ⟨_,(read_step hx hm.sweep.ordered).congr (.of_forall fun _ =>
      (Function.iterate_succ_apply' ..).symm),read_next hn hm⟩

end
end Tidal.Latitude
