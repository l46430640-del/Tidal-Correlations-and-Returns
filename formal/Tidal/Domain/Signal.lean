import Tidal.Domain.Areal

open Set Filter Topology Real
namespace Tidal.Domain
noncomputable section
open Turn Tidal.Frame Tidal.Data
open scoped Classical ContDiff

/-! The metric is reconstructed on the common slab using area
time. A causal curve in the *global* metric cannot leave its
protected strip, regardless of the orbit velocities. -/

open Axis Shadow Selection

def valuesAt (R : ℝ) (b : Cell) (d : Frame.Vector) : Axis → ℝ
  | O => R^2*√(b 1)*√(b 6)*b 0*d.o
  | X => (1/√(b 6))*(d.x+b 8*d.b+b 7*(d.y+b 9*d.b))
  | Y => R*√(b 6)*(d.y+b 9*d.b)
  | B => R*√(b 1)*√(b 6)*d.b

def normSq (T : ℝ) (b : Cell) (d : Frame.Vector) :=
  let e := valuesAt (exp (-T)) b d
  Frame.inner e e

variable {A t x C β r : ℝ} {o : Orbit} {z : Solution A} {θ : ℝ → ℝ}

def signal (z : Solution A) (θ : ℝ → ℝ) (a b : ℝ) :=
  ∀ T ∈ Icc a b, ∃ d : Frame.Vector, d.o = 1 ∧ HasDerivAt θ d.b T ∧
    normSq T (z.field (T,θ T)) d ≤ 0

def link (z : Solution A) (p q : ℝ × ℝ) :=
  p.1 ≤ q.1 ∧ ∃ θ, signal z θ p.1 q.1 ∧ sin (θ p.1) = sin p.2 ∧ sin (θ q.1) = sin q.2

def connected (z : Solution A) := Relation.ReflTransGen (link z)

def scale (n : ℝ) (d : Frame.Vector) : Frame.Vector := ⟨d.o*n,d.x*n,d.y*n,d.b*n⟩

theorem norm_scale (n T : ℝ) (b : Cell) (d : Frame.Vector) :
    normSq T b (scale n d) = normSq T b d*n^2 := by
  have he (i) : valuesAt (exp (-T)) b (scale n d) i = valuesAt (exp (-T)) b d i*n := by
    cases i <;> simp only [valuesAt,scale] <;> ring
  simp only [normSq,Frame.inner,he]
  ring

def inLambda (d : Frame.Vector) : Frame.Vector := {d with o := 1}

theorem in_frame (ht : o.a ≤ t) (x c : ℝ) (d : Frame.Vector) (hd : d.o = o.n t) :
    valuesAt (o.R t) (radial o c (t,x)) d = values o c t x (inLambda d) := by
  have hp := o.npos ht
  funext i
  cases i <;>
    simp [valuesAt,values,inLambda,radial,encode,pack,Matrix.cons_val,lapse,Frame.root,U,V,
      Frame.base,pose,Polar.rates,hd]
  field_simp

theorem covers (o : Orbit) : SurjOn o.T (Ici o.a) (Ici (o.T o.a)) := by
  intro T hT
  obtain ⟨t,ht,h⟩ := ((eventually_ge_atTop o.a).and
    (o.T_atTop.eventually (eventually_ge_atTop T))).exists
  have hc : ContinuousOn o.T (Icc o.a t) :=
    fun _ hu => (o.dT hu.1).continuousAt.continuousWithinAt
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht hc (show T ∈ _ from ⟨hT,h⟩)
  exact ⟨s,hs.1,he⟩

theorem no_exit {a : ℝ} (h : Tail o C) (hβ : |β| = 1) (ha' : o.a ≤ a) (ht : a ≤ t)
    (hs : 3*r+budget o a < β*sin (θ a)) (hc : ContinuousOn θ (Icc a t))
    (hv : ∀ s ∈ Icc a t, 3*r ≤ β*sin (θ s) → ∃ v, HasDerivAt θ v s ∧ |v| ≤ o.R s) :
    3*r+budget o t < β*sin (θ t) := by
  let f := fun s => β*sin (θ s)-budget o s
  have hf : ContinuousOn f (Icc a t) :=
    (continuousOn_const.mul (continuous_sin.comp_continuousOn hc)).sub
      ((budget_continuous o).mono (fun _ h => ha'.trans h.1))
  have h0 : 3*r ≤ f a := by unfold f; linarith
  suffices 3*r < f t by unfold f at this; linarith
  by_contra! hh
  have hk : IsCompact {s | s ∈ Icc a t ∧ f s = 3*r} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hf continuousOn_const)
      (fun _ hp => hp.1)
  obtain ⟨s,hs',he⟩ := intermediate_value_Icc' ht hf (show 3*r ∈ _ from ⟨hh,h0⟩)
  obtain ⟨u,hu,hl⟩ := hk.exists_isLeast ⟨s,hs',he⟩
  obtain ⟨⟨ha,hu⟩,he⟩ := hu
  have hca : CausalOn o θ a u := by
    intro w hw
    apply hv w ⟨hw.1,hw.2.trans hu⟩
    have hp : 0 < budget o w := reach_pos _
    suffices 3*r ≤ f w by unfold f at this; linarith
    by_contra! hbad
    have hcw := hf.mono (Icc_subset_Icc_right (hw.2.trans hu))
    obtain ⟨y,hy,hey⟩ := intermediate_value_Icc' hw.1 hcw (show 3*r ∈ _ from ⟨hbad.le,h0⟩)
    have hh' := hl (show y ∈ _ from ⟨⟨hy.1,(hy.2.trans hw.2).trans hu⟩,hey⟩)
    rw [le_antisymm hw.2 (hh'.trans hy.2)] at hbad
    exact hbad.ne he
  have hx := hca.bound h ha' ha
  have hy := signed hβ (θ a) (θ u)
  rw [abs_sub_comm] at hy
  unfold f at he
  linarith only [hs,hx,hy,he]

def Clear (β r : ℝ) (p : ℝ × ℝ) := 3*r+reach p.1 < β*sin p.2

theorem stays {p q : ℝ × ℝ} (h : Tail o C) (hβ : |β| = 1) (hb : budget o o.a < r)
    (ht : o.T o.a ≤ p.1) (hs : Clear β r p) (hg : link z p q) (c : ℝ)
    (hz : ∀ s ≥ o.a, ∀ y, strip o β r s y → z.field (o.T s,y) = radial o c (s,y)) :
    Clear β r q := by
  obtain ⟨ha,θ,hw,hp,hq⟩ := hg
  obtain ⟨a,ha',hea⟩ := covers o ht
  obtain ⟨t,ht',het⟩ := covers o (ht.trans ha)
  have hat : a ≤ t := (o.T_strict.le_iff_le ha' ht').mp (by rwa [hea,het])
  change o.a ≤ a at ha'
  have hd (s : ℝ) (h' : s ∈ Icc a t) : o.T s ∈ Icc p.1 q.1 := by
    rw [← hea,← het]
    exact ⟨o.T_le ha' h'.1,o.T_le (ha'.trans h'.1) h'.2⟩
  unfold Clear at hs ⊢
  rw [← hp,← hea] at hs
  rw [← hq,← het]
  change 3*r+budget o t < β*sin ((θ ∘ o.T) t)
  apply no_exit (θ := θ ∘ o.T) (r := r) h hβ ha' hat hs
  · intro s h'
    obtain ⟨d,_,hd',_⟩ := hw _ (hd s h')
    exact (hd'.scomp s (o.dT (ha'.trans h'.1))).continuousAt.continuousWithinAt
  intro s h' hh
  have hu : o.a ≤ s := ha'.trans h'.1
  have hn : 0 < budget o s := reach_pos _
  have hx : strip o β r s (θ (o.T s)) := by unfold strip; simp only [Function.comp_apply] at hh; linarith
  obtain ⟨d,h0,hv,he⟩ := hw _ (hd s h')
  have hs' : normSq (o.T s) (z.field (o.T s,θ (o.T s))) (scale (o.n s) d) ≤ 0 := by
    rw [norm_scale]
    exact mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)
  have hg : (scale (o.n s) d).o = o.n s := by simp [scale,h0]
  rw [hz s hu _ hx,normSq,o.area_eq hu,in_frame hu _ _ _ hg] at hs'
  exact ⟨d.b*o.n s,hv.comp s (o.dT hu),angle_speed hu c (θ (o.T s)) (inLambda (scale (o.n s) d)) rfl hs'⟩

theorem propagated {p q : ℝ × ℝ} (h : Tail o C) (hβ : |β| = 1) (hb : budget o o.a < r)
    (ht : o.T o.a ≤ p.1) (hs : Clear β r p) (hg : connected z p q) (c : ℝ)
    (hz : ∀ s ≥ o.a, ∀ y, strip o β r s y → z.field (o.T s,y) = radial o c (s,y)) :
    o.T o.a ≤ q.1 ∧ Clear β r q := by
  induction hg with
  | refl => exact ⟨ht,hs⟩
  | tail _ hw ih => exact ⟨ih.1.trans hw.1,stays h hβ hb ih.1 ih.2 hw c hz⟩

variable {δ d σ l ε c y : ℝ} {u : Flux.Base} {a b : Train}

theorem disjoint_cones {z : Solution (u 0)} (h : Setup δ d C σ u)
    (hz : Global z (initial u c l (margin d) ε)) (hl : l ∈ selected C σ u)
    (hr : l+ε ∈ selected C σ u) (ha : Launch a (datum u l)) (hb : Launch b (datum u (l+ε)))
    (hx : x ∈ first d) (hy : y ∈ second d) (p : ℝ × ℝ)
    (hp : connected z (u 0,x) p) (hq : connected z (u 0,y) p) : False := by
  have hm := h.arcs.buffer
  have hu : Clear 1 (margin d) (u 0,x) := by
    simp only [Clear,one_mul]
    linarith [h.arcs.upper hx,h.small]
  have hv : Clear (-1) (margin d) (u 0,y) := by
    simp only [Clear,neg_one_mul]
    linarith [h.arcs.lower hy,h.small]
  have he := (propagated (tail h.family hl ha) (by simp : |(1:ℝ)| = 1)
    ((launch_budget ha).trans_lt h.small) (launch_T ha).le hu hp c
    (fun _ hs _ hw => agreement (by simp : |(1:ℝ)| = 1) ha hs (tail h.family hl ha) hz
      (fun _ hx => cover_left hm ha hx c ε) hw)).2
  have hf := (propagated (tail h.family hr hb) (by simp : |(-1:ℝ)| = 1)
    ((launch_budget hb).trans_lt h.small) (launch_T hb).le hv hq c
    (fun _ hs _ hw => agreement (by simp : |(-1:ℝ)| = 1) hb hs (tail h.family hr hb) hz
      (fun _ hx => cover_right hm hb hx c) hw)).2
  unfold Clear at he hf
  linarith only [he,hf,hm,reach_pos p.1]

theorem isolated {z : Solution (u 0)} (h : Setup δ d C σ u)
    (hz : Global z (initial u c l (margin d) ε)) (hl : l ∈ selected C σ u)
    (hr : l+ε ∈ selected C σ u) (hx : x ∈ first d) (hy : y ∈ second d)
    {p q : ℝ × ℝ} (hp : connected z (u 0,x) p) (hq : connected z (u 0,y) q) :
    ¬connected z p q ∧ ¬connected z q p := by
  obtain ⟨a,ha⟩ := launch hl.1.1 (by rw [datum_eq]; rfl)
  obtain ⟨b,hb⟩ := launch hr.1.1 (by rw [datum_eq]; rfl)
  have hd := disjoint_cones h hz hl hr ha hb hx hy
  exact ⟨fun h' => hd q (hp.trans h') hq,fun h' => hd p hp (hq.trans h')⟩

end
end Tidal.Domain
