import Tidal.Projection.Narrow

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Projection
noncomputable section
open scoped NNReal

open Real Tides Spectral Optics Precision
open Critical (third mixed Ray)
open scoped Classical Matrix
variable {M N U V : Mat} {t c : ℂ} {x y z : ℝ}

open Turn Shadow Tidal.Frame Particle Pulse Residue Instant
open Liouville Particle.Sky Tidal.Data
variable {ι : Type} {s : Scale ι} {m n : ι → Mat} {X Y Z' : Z s.K}
  {v : ι → Velocity} {σ : s.K}

theorem expansion (hp : power M ≠ 0) :
    third (foot M) = (Complex.ofReal (base M/slack M))^3 *
      (third M - 3*(slope M*(power M:ℂ))*(mixed M/(power M:ℂ)) +
        3*slope M*(slope M*(power M:ℂ))*star (mixed M/(power M:ℂ)) -
        slope M^3*star (third M)) := by
  have he := Critical.cubic M (-slope M)
  rw [Critical.normal,neg_neg] at he
  rw [foot,third_scale,he,star_div₀,Complex.star_def,Complex.conj_ofReal]
  have := Complex.ofReal_ne_zero.mpr hp
  field_simp
  ring

theorem amplitude {Q F B : Z s.K}
    (hp : ∀ᶠ i in s.u, power (m i) ≠ 0)
    (hinv : Read s (fun i => 1/power (m i)) 0)
    (hq : CRead s (fun i => invariant (m i)) Q)
    (hf : CRead s (fun i => third (m i)) F)
    (hb : CRead s (fun i => mixed (m i)/(power (m i):ℂ)) B) :
    CRead s (fun i => third (foot (m i))) (F-3*(Q/2)*B) := by
  obtain ⟨hd,ht,ha⟩ := parameters hp hinv hq
  have h₃ := CRead.ofNat s 3
  have hr := (ha.cast.pow 3).mul (((hf.sub ((h₃.mul hd).mul hb)).add
    (((h₃.mul ht).mul hd).mul hb.star)).sub ((ht.pow 3).mul hf.star))
  simp only [map_one,one_pow,one_mul,mul_zero,zero_mul,zero_pow (by decide : 3 ≠ 0),
    sub_zero,add_zero] at hr
  exact hr.congr (hp.mono fun _ hi => (expansion hi).symm)

end
end Tidal.Projection
