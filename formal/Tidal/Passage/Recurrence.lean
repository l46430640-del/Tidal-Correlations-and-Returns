import Tidal.Passage.Strong

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Passage
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Pulse Surge
variable {a : Train} {i j : ℕ} {t u v x y d c b w θ δ : ℝ} {o : Orbit}

theorem arrangement (o : Orbit) : ∃ a : Train, a.o = o := by
  obtain ⟨u,hu,hz⟩ := o.zero_later le_rfl
  obtain ⟨z,_,hc⟩ := Orbit.sequence hu.le hz
  exact ⟨⟨o,z,hc⟩,rfl⟩

theorem escapes (a : Train) (ha : sin θ ≠ 0) :
    Tendsto (fun i => Zoom.pivot a i θ) atTop atTop :=
  later (j := id) tendsto_id ((peaks a ha).mono fun _ h => h.arc)

theorem recurrent (a : Train) :
    ∃ q ∈ Icc 1 phi, ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun m => Q a (j m)) atTop (𝓝 q) ∧
      ∀ θ : ℝ, sin θ ≠ 0 →
      let f := fun m => Zoom.pivot a (j m) θ
      Tendsto f atTop atTop ∧
      Tendsto (fun m => normalized a.o (f m) θ) atTop (𝓝 (3/(4*skew q^3))) ∧
      Tendsto (fun m => invariant a.o (f m) θ) atTop atTop ∧
      Tendsto (readingAt a θ ∘ j) atTop (𝓝 (magnetic q)) := by
  obtain ⟨q,hq,j,hj,h⟩ := optimum a
  refine ⟨q,hq,j,hj,h,fun θ ha => ?_⟩
  have ht := (escapes a ha).comp hj
  have hp := hj.eventually (peaks a ha)
  have hl := invariant_limit hj hq.1 h hp
  have hr := skew_pos hq.1
  exact ⟨ht,hl,unbounded ht (by positivity) hl,balance_limit hj hq.1 h hp⟩

theorem many (o : Orbit) (ha : sin θ ≠ 0) :
    ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
      (∀ᶠ m in atTop, o.a < f m ∧ Taub.ξ (o.s (f m)) θ = 0 ∧ o.p (f m) ≠ 0) ∧
      Tendsto (fun m => invariant o (f m) θ) atTop atTop ∧
      ∃ b ≥ 6/(5*√5), Tendsto (fun m => normalized o (f m) θ) atTop (𝓝 b) := by
  obtain ⟨a,rfl⟩ := arrangement o
  obtain ⟨q,hq,j,hj,_,hp⟩ := recurrent a
  obtain ⟨ht,hn,hu,_⟩ := hp θ ha
  refine ⟨_,ht,?_,hu,_,bound hq,hn⟩
  filter_upwards [ht.eventually (eventually_gt_atTop a.o.a),hj.eventually (peaks a ha)]
    with m hm h using ⟨hm,h.middle,h.nz⟩

theorem remaining (o : Orbit) (ha : sin θ ≠ 0) {f : ℝ → ℝ}
    (ht : o.a ≤ t) (hf : ∀ u ≥ t, HasDerivAt f (lapse o u θ) u) :
    ∃ L, Tendsto f atTop (𝓝 L) ∧
      ∀ c < 32/(135*√5), ∃ᶠ u in atTop,
        Taub.ξ (o.s u) θ = 0 ∧ o.p u ≠ 0 ∧ c < (L-f u)^4*invariant o u θ := by
  obtain ⟨L,hL,hb⟩ := lifetime ht hf
  obtain ⟨p,hp,hs,_,b,hu,hn⟩ := many o ha
  refine ⟨L,hL,fun c hc H => ?_⟩
  have hx : c < (2/3:ℝ)^4*b :=
    hc.trans_le (le_trans (by field_simp; norm_num : 32/(135*√5) ≤ (2/3:ℝ)^4*(6/(5*√5)))
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  obtain ⟨m,⟨hm,he,hy⟩,ht',hd,h⟩ := (hs.and ((hp.eventually (eventually_ge_atTop t)).and
    ((((hn.const_mul ((2/3:ℝ)^4)).eventually (lt_mem_nhds hx))).and (hp.eventually H)))).exists
  apply h
  have hd' : c < (2/3:ℝ)^4*normalized o (p m) θ := hd
  unfold normalized at hd'
  rw [← mul_assoc,← mul_pow] at hd'
  exact ⟨he,hy,hd'.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by norm_num) (reserve_pos hm.le θ).le) (hb _ ht').1 4)
    (abs_nonneg _))⟩

end
end Tidal.Passage
