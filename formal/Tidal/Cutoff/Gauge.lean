import Tidal.Location.Calibration
import Tidal.Spectrum.Physical

open Set Filter Topology Real
namespace Tidal.Cutoff
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides
open scoped Classical
open Pulse Spectral

/-! To control a first passage of the spectral radius it suffices
to keep the quadratic coefficient nonzero. This does not require
lower bounds for all three roots or monotonicity of the curvature. -/

def gauge (r : Polar) := √(size r)/2
def K (o : Orbit) (θ : ℝ → ℝ) (t : ℝ) := inverse (pose o t (θ t)) (lapse o t (θ t))

theorem measured {o : Orbit} (θ : ℝ → ℝ) {t : ℝ} (ht : o.a ≤ t) :
    IsScale (physical (pose o t (θ t)) (lapse o t (θ t))) (K o θ t) :=
  spectrum (pose_valid ht _) (lapse_pos ht _)

theorem continuous {o : Orbit} {θ : ℝ → ℝ} {t v : ℝ} (ht : o.a ≤ t)
    (hθ : HasDerivAt θ (o.R t*v) t) : ContinuousAt (K o θ) t := by
  obtain ⟨hf,hg⟩ := (track_rules t).both (track ht hθ)
  have h := continuous_radius.continuousAt.comp
    (hf.velocity.continuousAt.prodMk_nhds hg.velocity.continuousAt)
  have hl := (Particle.d_lapse ht hθ).continuousAt
  exact h.sqrt.div (hl.const_mul 2) (mul_pos two_pos (lapse_pos ht _)).ne'

variable {ι : Type} {s : Scale ι} {f : ι → Polar} {I J : Z s.K}

theorem gauge_read (hi : CRead s (fun i => quad (data (f i))) I)
    (hj : CRead s (fun i => cubic (data (f i))) J) (hn : I ≠ 0) :
    ∃ k, Read s (fun i => gauge (f i)) k ∧ 0 < k := by
  obtain ⟨a,ha,hp,hs⟩ := hi.norm
  obtain ⟨b,hb,_⟩ := hj.norm
  obtain ⟨r,hr⟩ := bounded (((Read.one s).add ha).add hb) (f := fun i => size (f i))
    (.of_forall fun i => (abs_of_nonneg (nonneg ..)).le.trans (bound ..))
  have hne : r ≠ 0 := by
    have h := ha.le ((Read.ofNat s 3).mul (hr.pow 2)) (.of_forall fun _ => sum_bound ..)
    intro hx
    rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact (ns_pos.mpr hn).ne' (by rw [← hs,le_antisymm h hp]; norm_num)
  obtain ⟨k,hk,hm,he⟩ := hr.sqrt (.of_forall fun _ => nonneg ..)
  exact ⟨_,hk.half,half_pos (hm.lt_of_ne fun hh => hne (by rw [← he,← hh]; norm_num))⟩

variable {a : ι → Train} {j : ι → ℕ} {C δ : ℝ}
variable {t θ : ι → ℝ}

theorem gauge_full (e : Prior s a j C) (ht : ∀ᶠ i in s.u, t i ∈ arc (a i) (j i))
    (hp : 0 < δ) (ha : ∀ᶠ i in s.u, δ ≤ |sin (θ i)|) :
    ∃ k, Read s (fun i => gauge (atPoint a t θ i)) k ∧ 0 < k := by
  obtain ⟨h,z,hh,hz,_⟩ := angles s a t θ
  rcases s.u.em (fun i => |(a i).o.s (t i)| ≤ (a i).T (j i-1)/4) with hs|hs
  · obtain ⟨x,m⟩ := (now e).base
    obtain ⟨n,D,p⟩ := Pulse.central e m ht hs hh hz
    obtain ⟨hi,hj,_,_,hn⟩ := p.tide m.sweep (v := fun _ => 0) (.of_forall fun _ => by norm_num)
    exact gauge_read hi hj hn
  have he := tiny (s := s) (f := fun i => |(a i).o.s (t i)|) (by norm_num : (0:ℝ)<1/4)
    ((e.height.and hs).mono fun _ hi => by linarith only [hi.1,not_le.mp hi.2])
  have hl : ∃ k, Epoch s a k C ∧ ∀ᶠ i in s.u, t i ∈ leg (a i) (k i) := by
    rcases Ultrafilter.eventually_or.mp (ht.mono fun _ hi => legs hi) with hu|hu
    · exact ⟨_,e,hu⟩
    exact ⟨j,now e,hu⟩
  obtain ⟨k,ek,hk⟩ := hl
  obtain ⟨d,hd,_⟩ := read_dir s a k
  obtain ⟨rfl,rfl⟩ := compressed hd hk hp ha he hh hz
  obtain ⟨x,m⟩ := ek.base
  obtain ⟨_,_,_,_,_,r⟩ := model_far ek hk hd hh hz
  obtain ⟨hg,hv⟩ := retained ek m hk hd r
  obtain ⟨hx,hy,_⟩ := kasner_value m.speed m.lower m.upper m.law hg hv
  exact gauge_read r.polynomial.1 r.polynomial.2 ((map_ne_zero cx).mpr (mul_pos hx hy).ne')

structure Stable (a : Train) (i : ℕ) (t x : ℝ) : Prop where
  pos : 0 < gauge (pose a.o t x)
  small : |log (gauge (pose a.o t x))| ≤ a.T (i-1)/32
  rim : -log (root (a.o.s t) x) ≤ a.T (i-1)/32
  middle : event (pose a.o t x) → |a.o.s t| ≤ a.T (i-1)/4

theorem stable (C : ℝ) (hd : 0 < δ) : ∀ᶠ w in scans C δ, Stable w.a w.j w.t w.θ := by
  apply ultra
  intro u hu
  have e := scan_prior hu
  obtain ⟨k,hk,hp⟩ := gauge_full e (.of_forall Scan.arc) hd (.of_forall Scan.clear)
  have hb : (0:ℝ) < 1/32 := by norm_num
  filter_upwards [hk.positive hp,hk.ratio hp.ne' _ hb,hk.finite _ hb,
    ((start_top C δ).mono_left hu).eventually (eventually_ge_atTop (-16*log δ)),
    (scan_window C hd).filter_mono hu] with w hw he hf hr hm
  change 0 < gauge w.pose at hw
  change exp (-(1/32*w.a.T (w.j-1))) < |gauge w.pose| at he
  change |gauge w.pose| ≤ exp (1/32*w.a.T (w.j-1)) at hf
  rw [abs_of_pos hw,← log_lt_log_iff (exp_pos _) hw,log_exp] at he
  rw [abs_of_pos hw,← log_le_log_iff hw (exp_pos _),log_exp] at hf
  refine ⟨hw,abs_le.mpr (by change _ ≤ log (gauge w.pose) ∧ log (gauge w.pose) ≤ _
                            constructor <;> linarith only [he,hf]),?_,fun hi => (hm hi).short⟩
  have hh := log_le_log hd (w.clear.trans (cone_lower (w.a.o.s w.t) w.θ))
  rw [root,log_sqrt (cone_pos ..).le]
  change -16*log δ ≤ w.a.T (w.j-1) at hr
  linarith only [hr,hh]

def StableOn (a : Train) (δ : ℝ) :=
  ∀ i t x, t ∈ arc a i → δ ≤ |sin x| → Stable a i t x

theorem stableOn (C : ℝ) (hd : 0 < δ) :
    ∃ A, ∀ a, Controlled a C → A ≤ a.T 0 → StableOn a δ := by
  obtain ⟨A,hA⟩ := scan_late (stable C hd)
  exact ⟨A,fun a hc ht i t x hi hx => hA ⟨a,i,hc,t,x,hi,hx⟩
    (ht.trans (a.time_mono.monotone (Nat.zero_le _)))⟩

end
end Tidal.Cutoff
