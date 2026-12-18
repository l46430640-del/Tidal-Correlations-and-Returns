import Tidal.Residue.Complex

open Set Filter Topology Real
namespace Tidal.Residue
noncomputable section
open scoped Classical

/-! Transfer of rational expressions over a scale. -/

macro "in_residue" : tactic =>
  `(tactic| (
    repeat' first
    | assumption
    | apply Read.add
    | apply Read.sub
    | apply Read.div
    | apply Read.mul
    | apply Read.neg
    | apply Read.pow
    | apply Read.abs
    | apply Read.inv
    | apply CRead.add
    | apply CRead.sub
    | apply CRead.div
    | apply CRead.mul
    | apply CRead.neg
    | apply CRead.pow
    | apply Read.cast
    | apply CRead.normSq
    | apply CRead.star
    | exact Read.zero _
    | exact Read.one _
    | exact Read.ofNat _ _
    | exact Read.const _ _
    | exact CRead.zero _
    | exact CRead.one _
    | exact CRead.ofNat _ _
    all_goals first | positivity | norm_num
  ))

variable {ι : Type} {s : Scale ι} {f g : ι → ℝ} {x y : s.K}
variable {F G : ι → ℂ} {z w : Z s.K}

theorem Read.eq_of_sub (hf : Read s f x) (hg : Read s g y) (e : x = y) :
    Read s (fun i => f i-g i) 0 := by
  subst y
  simpa only [sub_self] using hf.sub hg

theorem Read.slow (hf : Read s f x) (h : x ≠ 0) {a : ℝ} (ha : 0 < a)
    (hg : Read s g 0) : ∀ᶠ i in s.u, |g i| < a*|f i| := by
  apply hg.abs.lt ((Read.const s a).mul hf.abs)
  rw [abs_zero]
  exact mul_pos (Read.nn ha) (abs_pos.mpr h)

theorem CRead.of_norm (hf : Read s (fun i => ‖F i‖) x) : ∃ z, CRead s F z := by
  obtain ⟨a,ha⟩ := bounded hf (f := fun i => (F i).re)
    (.of_forall fun i => Complex.abs_re_le_norm _)
  obtain ⟨b,hb⟩ := bounded hf (f := fun i => (F i).im)
    (.of_forall fun i => Complex.abs_im_le_norm _)
  exact ⟨⟨a,b⟩,ha,hb⟩

theorem CRead.zero_iff : CRead s F 0 ↔ Read s (fun i => ‖F i‖) 0 := by
  constructor
  · intro h
    obtain ⟨r,hr,_,he⟩ := h.norm
    simp at he
    rwa [he] at hr
  intro h
  obtain ⟨z,hz⟩ := CRead.of_norm h
  obtain ⟨r,hr,_,he⟩ := hz.norm
  rw [hr.only h] at he
  have hh : z = 0 := by
    by_contra h'
    exact (ns_pos.mpr h').ne (by simpa using he)
  rwa [hh] at hz

theorem CRead.close (hf : CRead s F z) (hg : CRead s G z) :
    Read s (fun i => ‖F i-G i‖) 0 := by
  apply CRead.zero_iff.mp
  simpa only [sub_self] using hf.sub hg

theorem ultra {l : Filter ι} {P : ι → Prop}
    (h : ∀ u : Ultrafilter ι, ↑u ≤ l → ∀ᶠ i in u, P i) : ∀ᶠ i in l, P i :=
  Filter.mem_iff_ultrafilter.mpr h

/-- Exponential accuracy on each ultrafilter gives a common positive
exponent on the original parameter family. -/
theorem uniform {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    (h : ∀ u : Ultrafilter ι, ∀ hu : ↑u ≤ l, Read ⟨u,t,ht.mono_left hu⟩ f 0) :
    ∃ a > (0:ℝ), ∀ᶠ i in l, |f i| ≤ exp (-(a*t i)) := by
  by_contra! hb
  let J := {a : ℝ // 0 < a}
  have : Nonempty J := ⟨⟨1,one_pos⟩⟩
  let m : J → Filter ι := fun a =>
    l ⊓ 𝓟 {i | exp (-(a.val*t i)) < |f i| ∧ 0 ≤ t i}
  have hm : Monotone m := by
    intro a b hab
    refine inf_le_inf_left _ (principal_mono.mpr ?_)
    rintro i ⟨hi,h0⟩
    exact ⟨(exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hab h0))).trans_lt hi,h0⟩
  have hn : (iInf m).NeBot := by
    apply iInf_neBot_of_directed' (fun a b => ⟨min a b,hm (min_le_left ..),hm (min_le_right ..)⟩)
    exact fun a => frequently_iff_neBot.mp
      ((hb _ a.property).and_eventually (ht.eventually (eventually_ge_atTop 0)))
  let u := Ultrafilter.of (iInf m)
  have hu (a : J) : ↑u ≤ m a := (Ultrafilter.of_le _).trans (iInf_le m a)
  obtain ⟨a,ha,he⟩ := small_iff.mp (h u ((hu ⟨1,one_pos⟩).trans inf_le_left))
  have hh : ∀ᶠ i in u, exp (-(a*t i)) < |f i| ∧ 0 ≤ t i :=
    le_principal_iff.mp ((hu ⟨a,ha⟩).trans inf_le_right)
  obtain ⟨_,hl,hr,_⟩ := (he.and hh).exists
  exact hr.not_ge hl

theorem lift_forall {l : Filter ι} {P : ι → Type} [∀ i, Nonempty (P i)]
    {Q : ∀ i, P i → Prop}
    (h : ∀ (u : Ultrafilter ι), ↑u ≤ l → ∀ p : (i : ι) → P i, ∀ᶠ i in u, Q i (p i)) :
    ∀ᶠ i in l, ∀ p, Q i p := by
  have hi (i : ι) : ∃ p, Q i p → ∀ r, Q i r := by
    by_cases he : ∀ r, Q i r
    · exact ⟨Classical.arbitrary _,fun _ => he⟩
    push Not at he
    obtain ⟨p,hp⟩ := he
    exact ⟨p,fun h => (hp h).elim⟩
  choose p hp using hi
  exact ultra fun u hu => (h u hu p).mono hp

end
end Tidal.Residue
