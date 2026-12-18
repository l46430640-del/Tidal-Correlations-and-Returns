import Tidal.Instant.Freeze

open Set Filter Topology Real
namespace Tidal.Instant
noncomputable section
open Turn Shadow Tidal.Frame Tides Particle Pulse Residue Optics
open scoped Classical
open Liouville Particle.Sky Tidal.Data

/-! The sum of the two frozen contributions has exactly the
rational form computed from the spectral data. -/

def standard (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :=
  normal (o.h t) (lapse o t (p t 0)) (Particle.velocity o a p t)

theorem units (o : Orbit) (a : Mark) (p : ℝ → Plane) (t : ℝ) :
    standard o a p t = packet o a p t*o.h t/baseRate o p t := by
  simp only [standard,normal,Particle.velocity,frameAt,packet,baseRate,both]
  ring

theorem fraction {o : Orbit} {σ t : ℝ} (ht : o.a ≤ t) (hσ : |σ| = 1)
    (a : Mark) (p : ℝ → Plane) :
    frozen o a p σ t t = (1+σ*tilt (o.s t) (p t 0))/2/packet o a p t/decay o σ t := by
  have he : beam o σ t*factor σ (p t 0)/both o t (p t 0) =
      (1+σ*tilt (o.s t) (p t 0))/2 := by
    rw [div_eq_iff (both_pos ht _).ne']
    have hh := decompose ht (p t 0)
    have hx := polarize ht (p t 0)
    rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp hσ with h|h <;> rw [h] <;> linarith
  rw [← he,frozen,weight,baseRate]
  ring

theorem join {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n H P h w : R} (hw : 0 < w) (hl : 0 < 2*H-n-P) (hr : 0 < 2*H-n+P) :
    ((1+h)/2/w/(2*H-n-P)+(1-h)/2/w/(2*H-n+P))*(w*H) = model n H P h := by
  rw [model,sq_sub_sq]
  field_simp
  ring

variable {ι : Type} {s : Scale ι} {o : Orbit} {a : Mark} {p : ℝ → Plane}
  {C : ℝ} {t u : ι → ℝ} {H P n : s.K} {σ δ : ℝ} {h : s.K}

theorem time_left (p₀ : Traveller o a p C) (r : Local s o t H)
    (hn : Read s (fun i => o.n (t i)) n) (hp : Read s (fun i => o.p (t i)) P)
    (ht : Read s (fun i => tilt (o.s (t i)) (p (t i) 0)) h)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|) :
    Read s (fun i => remaining o a p (t i)*standard o a p (t i)) (model n H P h) := by
  obtain ⟨w,hw,he⟩ := p₀.energy r r.initial
  have hf {σ : ℝ} (hσ : |σ| = 1) :
      Read s (fun i => frozen o a p σ (t i) (t i))
        ((1+s.embed σ*h)/2/w/(2*H-n-s.embed σ*P)) ∧ 0 < 2*H-n-s.embed σ*P := by
    obtain ⟨hh,hx⟩ := slow r r.initial hσ hn hp
    refine ⟨(((((Read.one s).add ((Read.const s σ).mul ht)).half).div he hw.ne').div
      hh hx.ne').congr ?_,hx⟩
    exact r.starts.mono fun i hi => (fraction hi.active hσ a p).symm
  obtain ⟨hl,hl'⟩ := hf (by simp : |(1:ℝ)| = 1)
  obtain ⟨hr,hr'⟩ := hf (by simp : |(-1:ℝ)| = 1)
  simp only [map_neg,map_one,one_mul,neg_one_mul,← sub_eq_add_neg,sub_neg_eq_add] at hl hr hl' hr'
  have hm := ((integrate p₀ r hn hp hd hs).add (hl.add hr)).mul (he.mul r.sound)
  rw [zero_add,join hw hl' hr'] at hm
  exact hm.congr (.of_forall fun i => by simp only [sub_add_cancel,units]; ring)

theorem interval (p₀ : Traveller o a p C) (r : Local s o t H)
    (hd : 0 < δ) (hs : ∀ᶠ i in s.u, δ ≤ |sin (p (t i) 0)|)
    (hu : ∀ᶠ i in s.u, edge s (fun _ => o) t i ≤ u i)
    {v : s.K} (he : Read s (fun i => remaining o a p (t i)*standard o a p (t i)) v) :
    Read s (fun i => (elapsed o a p (u i)-elapsed o a p (t i))*standard o a p (t i)) v := by
  obtain ⟨_,_,hw⟩ := p₀.energy r r.initial
  have hh := he.sub ((distant p₀ r hd hs hu).mul (hw.mul r.sound))
  rw [zero_mul,sub_zero] at hh
  exact hh.congr (.of_forall fun i => by simp only [units]; unfold remaining Duration.left elapsed; ring)

end
end Tidal.Instant
