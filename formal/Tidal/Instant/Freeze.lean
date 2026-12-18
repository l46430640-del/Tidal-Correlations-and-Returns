import Tidal.Instant.Fall

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! An approximate primitive of the proper time along a geodesic.
Only the two decay rates, angular weights and a rescaled momentum
are frozen. The large exponentials themselves evolve exactly. -/

def weight (o : Orbit) (a : Mark) (p : ℝ → Plane) (σ t : ℝ) :=
  factor σ (p t 0)/packet o a p t

def frozen (o : Orbit) (a : Mark) (p : ℝ → Plane) (σ t u : ℝ) :=
  beam o σ u/baseRate o p t*(weight o a p σ t/decay o σ t)

def defect (o : Orbit) (a : Mark) (p : ℝ → Plane) (σ t u : ℝ) :=
  beam o σ u/baseRate o p t*(weight o a p σ u-decay o σ u*(weight o a p σ t/decay o σ t))

def balanceTime (o : Orbit) (a : Mark) (p : ℝ → Plane) (t u : ℝ) :=
  elapsed o a p u/baseRate o p t+frozen o a p 1 t u+frozen o a p (-1) t u

section
variable {o : Orbit} {a : Mark} {p : ℝ → Plane} {C t u σ θ K : ℝ}

theorem dfrozen (hu : o.a ≤ u) (a : Mark) (p : ℝ → Plane) (σ t : ℝ) :
    HasDerivAt (frozen o a p σ t) (-(decay o σ u)*beam o σ u/baseRate o p t*
      (weight o a p σ t/decay o σ t)) u :=
  ((dbeam hu σ).div_const _).mul_const _

theorem dbalanceTime (hp : Flight o a p) (hu : o.a ≤ u) (t : ℝ) :
    HasDerivAt (balanceTime o a p t) (defect o a p 1 t u+defect o a p (-1) t u) u := by
  have he : HasDerivAt (elapsed o a p) (intensity o a p u) u :=
    hp.projects.dproper (hp.zero.ge.trans hu)
  convert! (((he.div_const (baseRate o p t)).add (dfrozen hu a p 1 t)).add
    (dfrozen hu a p (-1) t)) using 1
  rw [intensity_eq hu,decompose hu]
  unfold defect weight
  ring

end

variable {ι : Type} {s : Scale ι} {o : Orbit} {a : Mark} {p : ℝ → Plane}
  {C : ℝ} {t u : ι → ℝ} {H P n : s.K} {σ δ : ℝ}

theorem slow (r : Local s o t H) (hu : Beyond s o t u) (hσ : |σ| = 1)
    (hn : Read s (fun i => o.n (t i)) n) (hp : Read s (fun i => o.p (t i)) P) :
    Read s (fun i => decay o σ (u i)) (2*H-n-s.embed σ*P) ∧ 0 < 2*H-n-s.embed σ*P := by
  have hh := r.energy hu
  have he := (((Read.two s).mul hh).sub (r.density hu hn)).sub
    ((Read.const s σ).mul (r.speed hu hp))
  exact ⟨he,he.mono_pos ((Read.const s (3/8)).mul hh) (mul_pos (Read.nn (by norm_num)) r.pos)
    ((r.active hu).mono fun _ hi => bound hi hσ)⟩

theorem weights (p₀ : Traveller o a p C) (r : Local s o t H) (hu : Beyond s o t u)
    (hn : Read s (fun i => o.n (t i)) n) (σ : ℝ) :
    ∃ v, Read s (fun i => weight o a p σ (t i)) v ∧ Read s (fun i => weight o a p σ (u i)) v := by
  obtain ⟨w,hw,he⟩ := p₀.energy r r.initial
  obtain ⟨c,hc⟩ := of_bound s (f := fun i => cos (p (t i) 0)) (a := 1)
    (.of_forall fun _ => abs_cos_le_one _)
  have hh : Read s (fun i => cos (p (u i) 0)) c := by simpa using (p₀.angle r hu).add hc
  exact ⟨_,(((Read.one s).sub ((Read.const s σ).mul hc)).half).div he hw.ne',
    (((Read.one s).sub ((Read.const s σ).mul hh)).half).div (p₀.packet_equal r hu hn he) hw.ne'⟩

theorem compensated (p₀ : Traveller o a p C) (r : Local s o t H) (hσ : |σ| = 1)
    (hn : Read s (fun i => o.n (t i)) n) (hp : Read s (fun i => o.p (t i)) P)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    (∀ u, Beyond s o t u → Read s (fun i => defect o a p σ (t i) (u i)) 0) ∧
    Read s (fun i => frozen o a p σ (t i) (edge s (fun _ => o) t i)) 0 := by
  obtain ⟨ha,hb⟩ := slow r r.initial hσ hn hp
  constructor
  · intro u hu
    obtain ⟨_,he⟩ := beam_share r hu hσ hd hs
    obtain ⟨v,hv,hw⟩ := weights p₀ r hu hn σ
    have hh := he.mul (hw.sub ((slow r hu hσ hn hp).1.mul (hv.div ha hb.ne')))
    rw [mul_div_cancel₀ _ hb.ne',sub_self,mul_zero] at hh
    exact hh
  obtain ⟨_,hv,_⟩ := weights p₀ r r.initial hn σ
  simpa only [zero_mul] using! (far_beam r hσ hd hs).mul (hv.div ha hb.ne')

theorem integrate (p₀ : Traveller o a p C) (r : Local s o t H)
    (hn : Read s (fun i => o.n (t i)) n) (hp : Read s (fun i => o.p (t i)) P)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    Read s (fun i => remaining o a p (t i)/baseRate o p (t i) -
      (frozen o a p 1 (t i) (t i)+frozen o a p (-1) (t i) (t i))) 0 := by
  obtain ⟨d₁,f₁⟩ := compensated p₀ r (by simp : |(1:ℝ)|=1) hn hp hd hs
  obtain ⟨d₂,f₂⟩ := compensated p₀ r (by simp : |(-1:ℝ)|=1) hn hp hd hs
  have he := r.change (f := fun i => balanceTime o a p (t i))
    (g := fun i w => defect o a p 1 (t i) w+defect o a p (-1) (t i) w) r.terminal
    (r.starts.mono fun i h _ hw => dbalanceTime p₀.flight (h.active.trans hw.1) _)
    (fun w hw => by simpa only [zero_add] using (d₁ w hw).add (d₂ w hw))
  have hm := (he.sub (f₁.add f₂)).add (distant p₀ r hd hs (.of_forall fun _ => le_rfl))
  rw [zero_add,sub_zero,zero_add] at hm
  exact hm.congr (.of_forall fun i => by unfold balanceTime remaining Duration.left elapsed; ring)

end
end Tidal.Instant
