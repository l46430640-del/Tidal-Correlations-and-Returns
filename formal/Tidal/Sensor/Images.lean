import Tidal.Sensor.Intermittent
import Tidal.Watch.Balance

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse Residue Tides Particle Instant
open scoped Classical Matrix

namespace Sensor
open BianchiIX Crossover

/-- Once the index reaches twice the logarithm of the expansion
precision, the instrumental contribution is at most ε². -/
theorem square (A C : ℝ) {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (B : ℝ)
    {S : Set ℝ} (hr : Watch.Regular S) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ i : ℕ, 2*log (m ε) ≤ i →
      ∀ {x}, x ∈ S → ∀ {b : Logbook A C x} {g}, Clear d b →
      Actual g b → ∀ N, Weighted η B b g i N →
        Watch.Sampled x ε i (Dial.q N-1) := by
  have hh : 1 < Entropy.h := by linarith only [Watch.Horizon.speed,log_three_gt_d9]
  obtain ⟨c,hc,L,hL⟩ := accuracy A C hd hη B hr hh
  filter_upwards [m_top.eventually (eventually_gt_atTop 0),
    m_top.eventually (eventually_ge_atTop (2/c)),(tendsto_log_atTop.comp m_top).eventually
      (eventually_ge_atTop (L:ℝ))] with ε hp hu hl i hi x hx b g h ha N he
  rw [Function.comp_apply] at hl
  have hm : L ≤ i := Nat.cast_le (α := ℝ) |>.mp (by linarith only [hi,hl,Nat.cast_nonneg (α := ℝ) L])
  apply (hL hx h ha i hm N he).trans
  rw [one_mul,exp_le_exp,neg_le_neg_iff]
  have ht := exp_le_exp.mpr hi
  rw [two_mul,exp_add,exp_log hp] at ht
  rw [div_le_iff₀ hc] at hu
  exact (mul_le_mul_of_nonneg_right hu hp.le).trans
    (by rw [mul_comm _ c,mul_assoc]; exact mul_le_mul_of_nonneg_left ht hc.le)

end Sensor

open Crossover Sensor

variable {δ d C σ l c η : ℝ} {u : Flux.Base} {D : Set ℝ}

theorem Family.scales (p : Family δ d C σ l c u D) :
    ∃ L ≥ 0, ∀ ε ∈ D,
      Watch.ScalePair (Selection.record u l) (phases u l D ε) ε L := by
  let P := 4*(u 0)^6
  let Q := 16*(4*(u 0)^3+1)
  refine ⟨max P Q,(show 0 ≤ P by unfold P; positivity).trans (le_max_left ..),?_⟩
  intro ε he
  have hp : 0 < ε := p.selection.law.positive he
  have hb := p.setup.family.bilip p.selection.base (p.selection.members _ he)
  rw [show l-(l+ε) = -ε by ring,abs_neg,abs_of_pos hp] at hb
  rw [phases,step,if_pos he]
  exact Watch.ScalePair.of_bounds hp (le_max_left ..) (le_max_right ..) hb.1 hb.2

/-- At a bit crossing the true scalar is obtained either from the
extreme root moduli or by inverting the positive-axis height. -/
theorem Actual.bit_input {A C x : ℝ} {b : Logbook A C x} {g : Weaver.Metric}
    (p : Actual g b) (f : Axes b) (a : ℕ) :
    Dial.q (f.weyl g (b.beat a))-1 = Ranks.decode (f.signal g (b.beat a)).re := by
  have h := (b.record.bit a).2
  have ht := (b.bit_pos a).le
  have hr := p.real_axis f ht
  let r := Pulse.body b.a b.θ (b.w.bit a)
  have he : special (f.weyl g (b.beat a)) = S r :=
    Complex.ext hr.1 ((hr.2.mpr h.1).trans h.1.symm)
  have hn : S r ≠ 0 := fun hz => (zero_lt_one.trans h.2).ne' (congrArg Complex.re hz)
  have hv := b.geodesic.unit _ ht
  have hy : r.valid := Frame.pose_valid (b.geodesic.zero.le.trans ht) _
  rw [same_shape _ (he.symm ▸ hn),he,Tilt.exact_ratio hy one_pos hv hn,
    (Spectral.recovery hy one_pos hv (.inr h)).1,Spectral.recover,
    if_neg (not_lt.mpr (zero_le_one.trans h.2.le)),Axes.signal,he,add_sub_cancel_left]

namespace Family

/-- Each scalar is the modulus ratio minus one from a single matrix.
The witnesses include both launch data and the two measurement events. -/
def Images (p : Family δ d C σ l c u D) (η B ε : ℝ) (a : ℕ) (P Q : ℝ) :=
  ∃ w x y v t b r, p.Pairing w x y v t b r ∧
    ∃ M N, Weighted η B b (p.world ε).g a M ∧ Weighted η B (r ε) (p.world ε).g a N ∧
      P = Dial.q M-1 ∧ Q = Dial.q N-1

variable {p : Family δ d C σ l c u D} {B ε : ℝ} {a : ℕ}

theorem Pairing.images {w x y v t b r} (z : p.Pairing w x y v t b r)
    {M N}
    (hp : Weighted η B b (p.world ε).g a M) (hq : Weighted η B (r ε) (p.world ε).g a N) :
    p.Images η B ε a (Dial.q M-1) (Dial.q N-1) :=
  ⟨w,x,y,v,t,b,r,z,M,N,hp,hq,rfl,rfl⟩

theorem Pairing.exact_images {w x y v t b r} (z : p.Pairing w x y v t b r)
    (η B ε : ℝ) (a : ℕ) (f : Axes b) (h : Axes (r ε)) {s τ : ℝ}
    (hs : s ∈ b.windowAt a) (ht : τ ∈ (r ε).windowAt a) :
    p.Images η B ε a (Dial.q (f.weyl (p.world ε).g s)-1)
      (Dial.q (h.weyl (p.world ε).g τ)-1) :=
  z.images (Weighted.exact _ _ _ f hs) (Weighted.exact _ _ _ h ht)

theorem Pairing.bit_images {w x y v t b r} (z : p.Pairing w x y v t b r)
    (η B : ℝ) {ε : ℝ} (he : ε = 0 ∨ ε ∈ D) (a : ℕ) (f : Axes b) (h : Axes (r ε)) :
    p.Images η B ε a (Ranks.decode (f.signal (p.world ε).g (b.beat a)).re)
      (Ranks.decode (h.signal (p.world ε).g ((r ε).beat a)).re) := by
  rw [← (z.here ε).toActual.bit_input,← (z.there ε he).toActual.bit_input]
  exact z.exact_images η B ε a f h (b.stamp_in .late a) ((r ε).stamp_in .late a)

theorem Pairing.available {w x y v t b r} (z : p.Pairing w x y v t b r)
    (η B ε : ℝ) (a : ℕ) : ∃ P Q, p.Images η B ε a P Q :=
  ⟨_,_,z.exact_images η B ε a (Axes.standard _) (Axes.standard _)
    (b.stamp_in .late a) ((r ε).stamp_in .late a)⟩

theorem sampled (p : Family δ d C σ l c u D) (hη : 0 < η) (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ a : ℕ, 2*log (m ε) ≤ a →
      ∀ e, e = 0 ∨ e ∈ D → ∀ P Q, p.Images η B e a P Q →
        Watch.Sampled (Selection.record u l) ε a P ∧ Watch.Sampled (phases u l D e) ε a Q := by
  obtain ⟨S,hr,hx,hy⟩ := p.selection.law.controls
  filter_upwards [Sensor.square (u 0) C p.setup.arcs.buffer hη B hr] with ε h a ha e he
  rintro _ _ ⟨w,x,y,v,t,b,r,z,M,N,hu,hn,rfl,rfl⟩
  obtain ⟨⟨hl,hg⟩,hs,hi⟩ := z.sites e he
  exact ⟨h a ha hx hl hg M hu,h a ha (hy _ he) hs hi N hn⟩

end Family

end
end Tidal.Letter
