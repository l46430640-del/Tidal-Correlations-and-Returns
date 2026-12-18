import Tidal.Sharp.Order

open Set Filter Topology Real
namespace Tidal.Sharp
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse Spectral
open scoped Classical

variable {ι : Type} {s : Scale ι} {b : ι → ℝ}
variable {f g d l : ι → ℝ} {x y : s.K}

theorem power (hf : Read s f x) (hg : Read s g x) (h : Fast s b (fun i => f i-g i)) (k : ℕ) :
    Fast s b (fun i => f i^k-g i^k) := by
  induction k with
  | zero => simpa only [Fast,sub_self,mul_zero,pow_zero] using Read.zero s
  | succ k ih =>
    apply ((ih.mul hf).add (h.mul (hg.pow k))).congr
    exact .of_forall fun i => by simp only [pow_succ]; ring

theorem quotient (h : Fast s b (fun i => f i-g i)) (k : Fast s b (fun i => d i-l i))
    (hg : Read s g x) (hd : Read s d y) (hl : Read s l y) (hy : y ≠ 0) :
    Fast s b (fun i => f i/d i-g i/l i) := by
  refine Fast.cancel ?_ hd hy
  apply (h.sub (k.mul (hg.div hl hy))).congr
  filter_upwards [hd.nonzero hy,hl.nonzero hy] with i hi hi'
  field_simp
  ring

theorem both (hf : Read s f x) (hg : Read s g x) (hx : 1 < x) (h : Fast s b (fun i => f i-g i)) :
    Fast s b (fun i => Pencil.hit (f i^2)-Pencil.hit (g i^2)) ∧
    Fast s b (fun i => Pencil.era (f i^2)-Pencil.era (g i^2)) := by
  have hq := power hf hg h 2
  have hk : Fast s b (fun i => (f i^2-1)-(g i^2-1)) := by simpa using hq
  have ha := (hf.pow 2).sub (Read.one s)
  have hb := (hg.pow 2).sub (Read.one s)
  have hc := Read.ofNat s 27
  have hl : Fast s b (fun i => 4*(f i^2-1)^3-4*(g i^2-1)^3) :=
    ((power ha hb hk 3).mul (Read.four s)).congr (.of_forall fun i => by ring)
  have hd := (Read.four s).mul (ha.pow 3)
  have he := (Read.four s).mul (hb.pow 3)
  have hh := sub_pos.mpr (one_lt_pow₀ hx (by decide : 2 ≠ 0))
  have hn : 4*(x^2-1)^3 ≠ 0 := by positivity
  refine ⟨quotient ?_ hl (hc.mul ((hg.pow 2).pow 2)).neg hd he hn,
    quotient ?_ hl (hc.mul (hg.pow 2)) hd he hn⟩
  · exact ((power (hf.pow 2) (hg.pow 2) hq 2).mul hc).neg.congr (.of_forall fun i => by ring)
  exact (hq.mul hc).congr (.of_forall fun i => by ring)

theorem calibration {r : Polar} (hr : r.valid) (he : event r) :
    (passage r → (S r).re = Pencil.hit (recover (S r)^2)) ∧
    (finish r → (S r).re = Pencil.era (recover (S r)^2)) := by
  have hu : (Particle.Velocity.mk 1 0 0 0).unit := by norm_num [Particle.Velocity.unit]
  have hl : (0:ℝ) < 1 := zero_lt_one
  obtain ⟨_,hp,hf⟩ := Spectral.calibration hr hl hu he
  rw [Boost.index hu hr hl,(recovery hr hl hu he).1] at hp hf
  exact ⟨fun h => congrArg Complex.re (hp h),fun h => congrArg Complex.re (hf h).2.1⟩

variable {a : ι → Train} {j : ι → ℕ} {C : ℝ} {X : Core s.K} {t θ : ι → ℝ} {h z : s.K}

theorem residual {q : ι → ℝ} (p : View s a j X t θ h z) (he : ∀ᶠ i in s.u, event (atPoint a t θ i))
    (hr : Read s q X.q) (hq : Fast s b (fun i => recover (S (atPoint a t θ i))-q i)) :
    Fast s b (fun i => discrepancy (atPoint a t θ i) (q i)) := by
  obtain ⟨hp,hf⟩ := both (p.recover he) hr p.sweep.ordered hq
  rcases s.u.em (fun i => passage (atPoint a t θ i)) with ha|ha
  · apply hp.congr
    filter_upwards [p.location,he,ha] with i ht hi hc
    have hr : (atPoint a t θ i).valid := pose_valid (active ht) _
    rw [discrepancy,if_pos hc,(calibration hr hi).1 hc]
  apply hf.congr
  filter_upwards [p.location,he,ha] with i ht hi hc
  have hr : (atPoint a t θ i).valid := pose_valid (active ht) _
  have hh := hi.resolve_left hc
  rw [discrepancy,if_neg hc,if_pos hh,(calibration hr hi).2 hh]

def error (x : Core ℝ) (r : Polar) (q ω : ℝ) :=
  |ω-x.q|+|ω-q|+|position x r|+|discrepancy r x.q|

theorem combined (e : Epoch s a j C) (m : Anchor s a j X)
    (ht : ∀ᶠ i in s.u, Window (a i) (j i) (t i) C)
    (he : ∀ᶠ i in s.u, event (atPoint a t θ i)) :
    Fast s (rate s a j t) (fun i => error (start a j i) (atPoint a t θ i)
      (Shadow.q (a i).r (j i)) (recover (S (atPoint a t θ i)))) ∧
    Fast s (rate s a j t) (fun i => |recover (S (atPoint a t θ i))-Shadow.q (a i).r (j i)| +
      |discrepancy (atPoint a t θ i) (Shadow.q (a i).r (j i))|) := by
  obtain ⟨h,z,n,D,p,M⟩ := central_window e m ht θ
  obtain ⟨u,v,w,g⟩ := approximate e m ht M (p.nonzero he)
  have hr := sharp_ratio e p g he
  have hq : Fast s (rate s a j t) (fun i => recover (S (atPoint a t θ i))-Shadow.q (a i).r (j i)) := by
    simpa only [start,sub_add_sub_cancel] using hr.add (reciprocal e m t)
  exact ⟨((hr.abs.add hq.abs).add (sharp_position e p g he).abs).add
    (residual p he p.read_q hr).abs,hq.abs.add (residual p he (m.shadow e) hq).abs⟩

end
end Tidal.Sharp
