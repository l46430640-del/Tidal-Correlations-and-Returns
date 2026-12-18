import Tidal.Calibration.Value

open Set Filter Topology Real
namespace Tidal.Pulse
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open BianchiIX

/-! Use the earlier of the two surrounding area times as a
conservative exponential scale for all readings on a sweep. -/

variable {a : Train} {θ : ℝ → ℝ} {j : ℕ → ℕ} {x C δ : ℝ} {w : Duration.Schedule a j}

def tape (a : Train) (j : ℕ → ℕ) (k : ℕ) := a.T (j k-1)

theorem tape_top (hc : Timing.Chain a x j C) : Tendsto (tape a j) atTop atTop :=
  a.diverges.comp ((tendsto_sub_atTop_nat 1).comp hc.increasing.tendsto_atTop)

theorem sampled (hc : Timing.Chain a x j C) (ha : Controlled a C)
    {u : Ultrafilter ℕ} (hu : (↑u : Filter ℕ) ≤ atTop) :
    Prior ⟨u,tape a j,(tape_top hc).mono_left hu⟩ (fun _ => a) j C := by
  obtain ⟨_,ht,_⟩ := Read.top (⟨u,tape a j,(tape_top hc).mono_left hu⟩ : Scale ℕ)
  exact ⟨.of_forall fun _ => ha,.of_forall fun _ => le_rfl,_,ht⟩

def number (a : Train) (θ : ℝ → ℝ) (t : ℝ) := (S (body a θ t)).re

def estimate (a : Train) (θ : ℝ → ℝ) (w : Duration.Schedule a j) (k : ℕ) :=
  Ranks.decode (number a θ (w.bit k))

structure Values (a : Train) (θ : ℝ → ℝ) (w : Duration.Schedule a j) (x : ℝ) (s : Scale ℕ)
    (q : s.K) : Prop where
  lower : 1 < q
  upper : q < 2
  raw : Read s (fun k => 1+gaussMap^[k] x) q
  calibrated : Read s (fun k => 1+estimate a θ w k) q
  hit : Read s (fun k => number a θ (w.hit (j k))) (Pencil.hit (q^2))
  era : Read s (fun k => number a θ (w.bit k)) (Pencil.era (q^2))

theorem Record.values (r : Record a j θ w) (hc : Timing.Chain a x j C)
    (h : complete a θ δ) (hd : 0 < δ) {s : Scale ℕ}
    (e : Prior s (fun _ => a) j C) : ∃ q, Values a θ w x s q := by
  obtain ⟨b,m⟩ := (now e).base
  have hr (t : ℕ → ℝ) (ht : ∀ k, t k ∈ arc a (j k)) :=
    view (t := t) (θ := fun k => θ (t k)) e m (.of_forall ht) hd
      (.of_forall fun k => ((h _).speed _ (ht k)).1)
  obtain ⟨_,_,pe⟩ := hr w.bit (fun k => (r.bit k).1)
  obtain ⟨_,_,ph⟩ := hr (fun k => w.hit (j k)) (fun k => r.hitArc _)
  obtain ⟨_,_,h2,he⟩ := pe.positive (.of_forall fun k => (r.bit k).2)
  have hs := (m.shadow (now e)).congr (.of_forall hc.rank)
  refine ⟨b.q,m.sweep.ordered,h2,hs,decode he (.of_forall fun k => (r.bit k).2.2)
    hs m.sweep.ordered h2,?_,he⟩
  have h0 := w.partialHit
  exact (ph.negative (.of_forall fun k => (r.hit (j k) (by have := first_two hc k; omega)).2)).2.2

theorem Values.ratio {s : Scale ℕ} {q : s.K} (hv : Values a θ w x s q) :
    Read s (fun k => -number a θ (w.hit (j k))/number a θ (w.bit k)-(1+estimate a θ w k)^2) 0 := by
  have hl := one_lt_pow₀ hv.lower (by decide : 2 ≠ 0)
  have hq := sub_pos.mpr hl
  have hp := zero_lt_one.trans hl
  have hn : Pencil.era (q^2) ≠ 0 := by unfold Pencil.era; positivity
  refine (hv.hit.neg.div hv.era hn).eq_of_sub (hv.calibrated.pow 2) ?_
  rw [Pencil.hit,Pencil.era]
  field_simp

theorem Values.decoded {s : Scale ℕ} {q : s.K} (hv : Values a θ w x s q) :
    Read s (fun k => estimate a θ w k-gaussMap^[k] x) 0 := by
  simpa only [add_sub_add_left_eq_sub] using hv.calibrated.eq_of_sub hv.raw rfl

theorem sharp {f : ℕ → ℝ} (hc : Timing.Chain a x j C) (ha : Controlled a C)
    (h : ∀ s : Scale ℕ, Prior s (fun _ => a) j C → Read s f 0) :
    ∃ c > 0, ∀ᶠ k in atTop, |f k| ≤ exp (-(c*tape a j k)) :=
  uniform (tape_top hc) (fun _ hu => h _ (sampled hc ha hu))

theorem fades {f : ℕ → ℝ} (hc : Timing.Chain a x j C) (ha : Controlled a C)
    (h : ∀ s : Scale ℕ, Prior s (fun _ => a) j C → Read s f 0) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨c,hc',he⟩ := sharp hc ha h
  exact squeeze_zero_norm' (by simpa only [norm_eq_abs] using! he)
    (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ((tape_top hc).const_mul_atTop hc')))

theorem Record.follows (r : Record a j θ w) (hc : Timing.Chain a x j C)
    (ha : Controlled a C) (h : complete a θ δ) (hd : 0 < δ) :
    Ranks.Follows x (estimate a θ w) ∧
    Tendsto (fun k => -number a θ (w.hit (j k))/number a θ (w.bit k)-(1+estimate a θ w k)^2)
      atTop (𝓝 0) ∧
    Tendsto (fun k => number a θ (w.hit (j k))-Pencil.hit ((1+gaussMap^[k] x)^2))
      atTop (𝓝 0) ∧
    Tendsto (fun k => number a θ (w.bit k)-Ranks.height (gaussMap^[k] x))
      atTop (𝓝 0) := by
  refine ⟨fades hc ha ?_,fades hc ha ?_,fades hc ha ?_,fades hc ha ?_⟩
  all_goals
    intro s e
    obtain ⟨q,hv⟩ := r.values hc h hd e
  · exact hv.decoded
  · exact hv.ratio
  · exact hv.hit.eq_of_sub (read_hit hv.raw hv.lower) rfl
  exact hv.era.eq_of_sub (read_era hv.raw hv.lower) rfl

end
end Tidal.Pulse
