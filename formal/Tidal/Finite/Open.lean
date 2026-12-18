import Tidal.Finite.Strict
import Tidal.Finite.Levels
import Tidal.Finite.Limits

open Set Filter Topology Real
namespace Tidal.Finite
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical

/-! Openness of the detector tests. A real crossing outside the
window cannot appear from either endpoint of a cut. -/

variable {ι : Type} {u : Ultrafilter ι} {x : ι → Core ℝ} {y : Core ℝ}
variable {r : ι → Polar} {p : Polar} {v : ι → ℝ} {w : ℝ}

theorem eq_lim {f g : ι → ℝ} {b c : ℝ} (hf : Tendsto f u (𝓝 b)) (hg : Tendsto g u (𝓝 c))
    (he : ∀ᶠ i in u, f i = g i) : b = c :=
  tendsto_nhds_unique (hf.congr' he) hg

theorem zero_lim {f : ι → ℝ} {b : ℝ} (hf : Tendsto f u (𝓝 b)) (he : ∀ᶠ i in u, f i = 0) :
    b = 0 := eq_lim hf tendsto_const_nhds he

theorem triggered (h : CoreLimit u x y) (e : Limit u r p)
    (ha : Apart y p) (hs : Tendsto (fun i => S (r i)) u (𝓝 (S p)))
    (ht : ∀ᶠ i in u, event (r i) ∨ zone (x i) (r i) ∧ signal (r i) = 0) :
    (event p ∨ zone y p ∧ signal p = 0) ∧ ∀ᶠ i in u, signal (r i) = 0 := by
  have hi : Tendsto (fun i => (S (r i)).im) u (𝓝 (S p).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hs
  have hr : Tendsto (fun i => (S (r i)).re) u (𝓝 (S p).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hs
  rcases Ultrafilter.eventually_or.mp ht with he|hz
  · have him := he.mono fun _ hh => hh.elim And.left And.left
    have hi0 := zero_lim hi him
    refine ⟨.inl ?_,him.mono fun _ hh => by rw [signal,hh,mul_zero]⟩
    rcases Ultrafilter.eventually_or.mp he with he|he
    · exact .inl ⟨hi0,(le_of_tendsto hr (he.mono fun _ hh => hh.2.le)).lt_of_ne (ha hi0).1⟩
    exact .inr ⟨hi0,(ge_of_tendsto hr (he.mono fun _ hh => hh.2.le)).lt_of_ne (ha hi0).2.1.symm⟩
  have he := hz.mono fun _ hh => hh.2
  have hy := h.coord e.h
  refine ⟨.inr ⟨⟨ge_of_tendsto hy (hz.mono fun _ hh => hh.1.1),?_⟩,
    zero_lim ((e.P.mul e.ζ).mul hi) he⟩,he⟩
  rcases Ultrafilter.eventually_or.mp (hz.mono fun _ hh => hh.1.2) with hl|hl
  · exact .inl (le_of_tendsto_of_tendsto hy h.levels.1 hl)
  obtain ⟨_,hh,hm⟩ := (hl.and h.half).exists
  exact .inr ⟨hm.mp hh.1,le_of_tendsto_of_tendsto hy h.levels.2 (hl.mono fun _ hh => hh.2)⟩

theorem stable (h : CoreLimit u x y) (e : Limit u r p)
    (hv : Tendsto v u (𝓝 w)) (ha : Apart y p) (hc : check y p w) :
    ∀ᶠ i in u, check (x i) (r i) (v i) ∧ Apart (x i) (r i) := by
  obtain ⟨hn,hs,hd⟩ := e.invariants hv hc.1
  have hr : Tendsto (fun i => (S (r i)).re) u (𝓝 (S p).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hs
  have hg : Tendsto (fun i => signal (r i)) u (𝓝 (signal p)) :=
    (e.P.mul e.ζ).mul (Complex.continuous_im.continuousAt.tendsto.comp hs)
  have hb : ∀ᶠ i in u, Apart (x i) (r i) := by
    refine Ultrafilter.eventually_imp.mpr fun he => ?_
    obtain ⟨h0,h1,h2,ht⟩ := ha (zero_lim (Complex.continuous_im.continuousAt.tendsto.comp hs) he)
    refine (hr.eventually_ne h0).and ((hr.eventually_ne h1).and ((hr.eventually_ne h2).and ?_))
    rcases h0.lt_or_gt with hn|hp
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := ht hn
      have side {c : ℝ} (hc : (S p).re ≠ c) :
          ∀ᶠ i in u, (S (r i)).re < c ↔ (S p).re < c := by
        simpa only [neg_lt_neg_iff] using same_side hr.neg (show -(S p).re ≠ -c by simpa using hc)
      filter_upwards [side h₃,side h₄,h.half,h.level,hr.eventually_ne h₃,hr.eventually_ne h₄]
        with i a b d e f g _
      exact ⟨a.trans (h₁.trans d.symm),b.trans (h₂.trans e.symm),f,g⟩
    exact (hr.eventually_const_lt hp).mono fun _ hi hn => (hi.not_gt hn).elim
  refine Eventually.and ?_ hb
  have hy := h.coord e.h
  have ht : Tendsto (fun i => rateY (x i) (r i) (v i)) u (𝓝 (rateY y p w)) :=
    h.coord ((e.angular hv).mul e.ζ)
  obtain ⟨hm,hu⟩ := h.levels
  obtain ⟨_,hc,h0,h1,h2⟩ := hc
  refine hn.and ((Ultrafilter.eventually_imp.mpr ?_).and
    ((Ultrafilter.eventually_imp.mpr ?_).and
    ((Ultrafilter.eventually_imp.mpr ?_).and (Ultrafilter.eventually_imp.mpr
      fun he => Ultrafilter.eventually_imp.mpr ?_))))
  · intro he
    obtain ⟨he,hz⟩ := triggered h e ha hs he
    have hc' := hc he
    have im : ∀ᶠ i in u, (S (r i)).im = 0 := by
      have hd' : Tides.slope p w ≠ 0 := hc'.elim (fun h => h.2.1.ne') fun h => h.2.1.ne
      have hp : p.P*p.ζ ≠ 0 := left_ne_zero_of_mul hd'
      filter_upwards [hz,(e.P.mul e.ζ).eventually_ne hp] with i hi hj
      exact (mul_eq_zero.mp hi).resolve_left hj
    rcases hc' with ⟨hp,hs,hl,hh⟩|⟨hp,hs,hb,⟨hl,hh⟩,hk⟩
    · filter_upwards [im,hr.eventually_lt_const hp.2,hd.eventually (lt_mem_nhds hs),
        hy.eventually (lt_mem_nhds hl),hy.eventually_lt hm hh] with i hi h1 h2 h3 h4
      exact .inl ⟨⟨hi,h1⟩,h2,h3,h4⟩
    filter_upwards [im,hr.eventually (lt_mem_nhds hp.2),hd.eventually_lt_const hs,h.half,
      hm.eventually_lt hy hl,hy.eventually_lt hu hh,same_side hr (ha hp.1).2.2.1,h.level]
      with i hi h1 h2 h3 h4 h5 h6 h7
    exact .inr ⟨⟨hi,h1⟩,h2,h3.mpr hb,⟨h4,h5⟩,h6.trans (hk.trans h7.symm)⟩
  · intro he
    obtain ⟨hl,hr⟩ := h0 (zero_lim hy he)
    exact (hg.eventually_lt_const hl).and (ht.eventually (lt_mem_nhds hr))
  · intro he
    obtain ⟨hl,hr⟩ := h1 (eq_lim hy hm he)
    exact (hg.eventually (lt_mem_nhds hl)).and (ht.eventually (lt_mem_nhds hr))
  intro hh
  obtain ⟨_,ha,hb⟩ := (he.and h.half).exists
  obtain ⟨hl,hr⟩ := h2 (hb.mp ha) (eq_lim hy hu hh)
  exact (hg.eventually_lt_const hl).and (ht.eventually (lt_mem_nhds hr))

end
end Tidal.Finite
