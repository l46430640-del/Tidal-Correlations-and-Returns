import Tidal.Trim.Escape

open Set Filter Topology Real
namespace Tidal.Trim
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Watch Crossover
open scoped ENNReal Classical

/-! Passage counts at a physical cutoff. The cutoff may fall
anywhere inside an era and need not define a stopping time. -/

def scale (s : ℝ) := s * log s
def strength := 6 / π^2

theorem strength_pos : 0 < strength := by unfold strength; positivity
theorem scale_pos {s : ℝ} (hs : 1 < s) : 0 < scale s :=
  mul_pos (zero_lt_one.trans hs) (log_pos hs)
theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop

def Rate (n : ℝ → ℕ) := Tendsto (fun s => (n s:ℝ)/s) atTop (𝓝 (1/h))

def Counts (x : ℝ) (F : ℝ → ℝ) := ∃ n : ℝ → ℕ, ∃ K : ℝ, Rate n ∧
  ∀ᶠ s in atTop, raw x (n s)-K ≤ F s ∧ F s ≤ raw x (n s+1)+K

structure Law (p : Pair) : Prop where
  fst : Unlimited p.1
  snd : Unlimited p.2
  restFst : Tendsto (fun n => rest p.1 n/normFactor n) atTop (𝓝 density)
  restSnd : Tendsto (fun n => rest p.2 n/normFactor n) atTop (𝓝 density)
  minLaw : Tendsto (fun n => least p n/normFactor n) atTop (𝓝 density)

theorem law : ∀ᵐ p ∂area, Law p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae unlimited,
    Measure.quasiMeasurePreserving_snd.ae unlimited,
    Measure.quasiMeasurePreserving_fst.ae trimmed,Measure.quasiMeasurePreserving_snd.ae trimmed,
    least_law] with p hx hy h1 h2 hm
  exact ⟨hx,hy,h1,h2,hm⟩

theorem Law.symm {p : Pair} (hp : Law p) : Law p.swap := by
  refine ⟨hp.snd,hp.fst,hp.restSnd,hp.restFst,?_⟩
  simpa only [least,Prod.fst_swap,Prod.snd_swap,min_comm] using hp.minLaw

theorem rescale {ι : Type*} {l : Filter ι} {f g : ι → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : Tendsto g l atTop) (hf : Tendsto (fun x => f x / g x) l (𝓝 r)) :
    Tendsto f l atTop ∧ Tendsto (fun x => scale (f x) / scale (g x)) l (𝓝 r) := by
  have ht : Tendsto f l atTop := by
    apply (hf.pos_mul_atTop hr hg).congr'
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with x hx
    exact div_mul_cancel₀ _ hx.ne'
  have hl := (((hf.log hr.ne').div_atTop (tendsto_log_atTop.comp hg)).add_const 1)
  rw [zero_add] at hl
  have hu := hf.mul hl
  rw [mul_one] at hu
  refine ⟨ht,hu.congr' ?_⟩
  filter_upwards [hg.eventually (eventually_gt_atTop 1),ht.eventually
    (eventually_gt_atTop 0)] with x hx hy
  have hz := zero_lt_one.trans hx
  have hw := log_pos hx
  simp only [scale,Function.comp_apply,log_div hy.ne' hz.ne']
  field_simp
  ring

variable {n k : ℝ → ℕ} {p : Pair}

theorem Rate.top (hn : Rate n) : Tendsto n atTop atTop :=
  (tendsto_natCast_atTop_iff (R := ℝ)).mp
    (rescale (div_pos one_pos hpos) tendsto_id hn).1

theorem Rate.min (hn : Rate n) (hk : Rate k) : Rate fun s => min (n s) (k s) := by
  unfold Rate at *
  have h1 := hn.min hk
  rw [min_self] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Nat.cast_min,min_div_div_right hs.le]

theorem Rate.max (hn : Rate n) (hk : Rate k) : Rate fun s => max (n s) (k s) := by
  unfold Rate at *
  have h1 := hn.max hk
  rw [max_self] at h1
  apply h1.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Nat.cast_max,max_div_div_right hs.le]

theorem Rate.succ (hn : Rate n) : Rate fun s => n s+1 := by
  unfold Rate at *
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero,id] using
    hn.add (tendsto_id.const_div_atTop 1)

theorem Rate.normal (hn : Rate n) {F : ℕ → ℝ}
    (hf : Tendsto (fun j => F j/normFactor j) atTop (𝓝 density)) :
    Tendsto (fun s => F (n s)/scale s) atTop (𝓝 strength) := by
  have ht := (hf.comp hn.top).mul (rescale (div_pos one_pos hpos) tendsto_id hn).2
  have he : density * (1/h) = strength := by
    have := log_two_pos
    unfold density h strength
    field_simp
  rw [he] at ht
  apply ht.congr'
  filter_upwards [hn.top.eventually (eventually_gt_atTop 1)] with s hs
  exact div_mul_div_cancel₀ (nLarge hs).ne'

variable {F G : ℝ → ℝ} {x : ℝ}

theorem Law.minimum (hp : Law p) (hx : Counts p.1 F) (hy : Counts p.2 G) :
    Tendsto (fun s => min (F s) (G s)/scale s) atTop (𝓝 strength) := by
  obtain ⟨n,A,hn,hf⟩ := hx
  obtain ⟨k,B,hk,hg⟩ := hy
  let K := max A B
  have hK := scale_top.const_div_atTop K
  have hl := ((hn.min hk).normal hp.minLaw).sub hK
  have hu := ((hn.max hk).succ.normal hp.minLaw).add hK
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [hf,hg,eventually_gt_atTop 1] with s hs ht he
    rw [← sub_div,least,← min_sub_sub_right]
    exact div_le_div_of_nonneg_right (min_le_min
      ((sub_le_sub (raw_mono _ (min_le_left ..)) (le_max_left ..)).trans hs.1)
      ((sub_le_sub (raw_mono _ (min_le_right ..)) (le_max_right ..)).trans ht.1))
      (scale_pos he).le
  filter_upwards [hf,hg,eventually_gt_atTop 1] with s hs ht he
  rw [← add_div,least,← min_add_add_right]
  exact div_le_div_of_nonneg_right (min_le_min
    (hs.2.trans (add_le_add (raw_mono _ (Nat.succ_le_succ (le_max_left ..))) (le_max_left ..)))
    (ht.2.trans (add_le_add (raw_mono _ (Nat.succ_le_succ (le_max_right ..))) (le_max_right ..))))
    (scale_pos he).le

theorem Counts.burst (hf : Counts x F) (hx : Unlimited x) (C : ℝ) :
    ∃ᶠ s in atTop, C * scale s < F s := by
  obtain ⟨n,K,hn,he⟩ := hf
  let f (i : ℕ) := 2*h*(i:ℝ)
  have hp : 0 < 2*h := mul_pos two_pos hpos
  have hv : Tendsto (fun i : ℕ => f i/(i:ℝ)) atTop (𝓝 (2*h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact (mul_div_cancel_right₀ _ (by positivity : (i:ℝ) ≠ 0)).symm
  obtain ⟨ht,hs⟩ := rescale hp tendsto_natCast_atTop_atTop hv
  have hu := (hs.const_mul C).add (factor_top.const_div_atTop K)
  have hb := hn.eventually_const_lt (show 1/(2*h) < 1/h from
    one_div_lt_one_div_of_lt hpos (by linarith [hpos]))
  apply ht.frequently
  apply (hx (C*(2*h)+1)).mp
  filter_upwards [eventually_gt_atTop 1,ht.eventually he,ht.eventually hb,
    hu.eventually_lt_const (by linarith : C*(2*h)+0 < C*(2*h)+1)] with i hi hz ha hu hr
  have hm : i ≤ n (f i) := by
    have hh : 0 < (i:ℝ) := by positivity
    rw [lt_div_iff₀ (show 0 < f i from mul_pos hp hh),show f i = 2*h*i from rfl,
      ← mul_assoc,one_div,inv_mul_cancel₀ hp.ne',one_mul] at ha
    exact_mod_cast ha.le
  change C * (scale (f i)/normFactor i) + K/normFactor i < _ at hu
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (nLarge hi)] at hu
  exact (lt_sub_iff_add_lt.mpr ((hu.trans hr).trans_le (raw_mono x hm))).trans_le hz.1

theorem Law.positive (hp : Law p) (hx : Counts p.1 F) (hy : Counts p.2 G) :
    ∀ᶠ s in atTop, 0 < F s ∧ 0 < G s := by
  filter_upwards [(hp.minimum hx hy).eventually_const_lt strength_pos,eventually_gt_atTop 1]
    with s he hs
  rw [lt_div_iff₀ (scale_pos hs),zero_mul,lt_min_iff] at he
  exact he

theorem Law.often (hp : Law p) (hx : Counts p.1 F) (hy : Counts p.2 G) (C : ℝ) :
    ∃ᶠ s in atTop, C * G s < F s := by
  let B := max 1 C
  have hb : 1 ≤ B := le_max_left _ _
  have hc : 0 < B := zero_lt_one.trans_le hb
  apply (hx.burst hp.fst (B*(strength+1))).mp
  filter_upwards [(hp.minimum hx hy).eventually_lt_const (lt_add_one _),
    hp.positive hx hy,eventually_gt_atTop 1] with s he hs hu ht
  rw [div_lt_iff₀ (scale_pos hu)] at he
  rw [mul_assoc] at ht
  have hh := (mul_lt_mul_of_pos_left he hc).trans ht
  rcases le_total (F s) (G s) with h|h
  · rw [min_eq_left h] at hh
    exact False.elim (hh.not_ge (le_mul_of_one_le_left hs.1.le hb))
  rw [min_eq_right h] at hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right ..) hs.2.le) hh

theorem Law.ratios (hp : Law p) (hx : Counts p.1 F) (hy : Counts p.2 G) :
    (∀ C : ℝ, ∃ᶠ s in atTop, C < F s/G s) ∧
    (∀ c : ℝ, 0 < c → ∃ᶠ s in atTop, 0 < F s/G s ∧ F s/G s < c) := by
  constructor
  · exact fun C => ((hp.often hx hy C).and_eventually (hp.positive hx hy)).mono
      fun _ he => (lt_div_iff₀ he.2.2).mpr he.1
  intro c hc
  apply ((hp.symm.often hy hx (1/c)).and_eventually (hp.positive hx hy)).mono
  rintro s ⟨hs,hF,hG⟩
  rw [one_div,inv_mul_lt_iff₀ hc] at hs
  exact ⟨div_pos hF hG,(div_lt_iff₀ hG).mpr hs⟩

theorem Rate.complete (hn : Rate n) (x : ℝ) : Counts x fun s => raw x (n s) := by
  refine ⟨n,0,hn,Eventually.of_forall fun s => ?_⟩
  rw [add_zero,sub_zero]
  exact ⟨le_rfl,raw_mono _ (Nat.le_succ _)⟩

theorem attained (x : ℝ) {n : ℕ} (hn : 0 < n) : ∃ i < n, peak x n = digit x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases le_total (peak x n) (digit x n) with h|h
    · exact ⟨n,by omega,max_eq_right h⟩
    rcases n.eq_zero_or_pos with h0|h0
    · subst n
      exact ⟨0,by decide,by simp [peak]⟩
    obtain ⟨i,hi,he⟩ := ih h0
    exact ⟨i,by omega,(max_eq_left h).trans he⟩

/-- A single *completed* era can outweigh the entire other record
by any factor, even when the latter includes its unfinished era. -/
theorem Law.one_era (hp : Law p) (hn : Rate n) (hy : Counts p.2 G) (C : ℝ) :
    ∃ᶠ s in atTop, ∃ i < n s, C * G s < (digit p.1 i:ℝ) := by
  have hx := hn.complete p.1
  have hd := ((hp.minimum hx hy).const_mul 2).sub (hn.normal hp.restFst)
  have hu := hd.eventually_const_lt (show 0 < 2*strength-strength by linarith [strength_pos])
  apply (hp.often hx hy (C+2)).mp
  filter_upwards [hu,hn.top.eventually (eventually_gt_atTop 0),eventually_gt_atTop 1]
    with s hs he ht hi
  obtain ⟨i,him,hi'⟩ := attained p.1 he
  refine ⟨i,him,?_⟩
  rw [← mul_div_assoc,← sub_div,lt_div_iff₀ (scale_pos ht),zero_mul,rest,hi'] at hs
  linarith only [min_le_right (raw p.1 (n s)) (G s),hs,hi]

end
end Tidal.Trim
