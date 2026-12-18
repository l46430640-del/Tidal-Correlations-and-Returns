import Tidal.Echo.Quiet

open Set Filter Topology Real
namespace Tidal.Echo
noncomputable section
open BianchiIX MeasureTheory Entropy
open Deviation (bit median)
open scoped Classical ENNReal

variable {x K : ℝ} {E : Set ℝ} {f : ℝ → ℝ} {b : ℕ → ℕ}

/-- Even coordinates carry the parameter; odd coordinates exclude
one unwanted sequence each. -/
theorem avoid {S : Set (ℕ → Bool)} (hs : S.Countable) :
    ∃ g : (ℕ → Bool) → ℕ → Bool, Continuous g ∧ Function.Injective g ∧ ∀ u, g u ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl|ht
  · exact ⟨id,continuous_id,Function.injective_id,by simp⟩
  obtain ⟨r,rfl⟩ := hs.exists_eq_range ht
  let g (u : ℕ → Bool) (n : ℕ) := if n%2 = 0 then u (n/2) else !r (n/2) n
  refine ⟨g,continuous_pi fun i => ?_,?_,?_⟩
  · by_cases hi : i%2 = 0
    · simpa [g,hi] using (continuous_apply (A := fun _ : ℕ => Bool) (i/2))
    simp only [g,if_neg hi]
    exact continuous_const
  · intro u v h
    funext i
    simpa [g] using congrFun h (2*i)
  · rintro u ⟨k,he⟩
    have hh := congrFun he (2*k+1)
    simp [g,show (2*k+1)/2 = k by omega] at hh

theorem silent (hm : x ∈ E) (hx : Freedom E f x) (h : Fiber E f K)
    (hc : ContinuousOn f E) (ht : ∀ z ∈ E, Crossover.Base (f z))
    (hk : IsCompact E) (hb : Tendsto b atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : (ℕ → Bool) → ℝ, Continuous g ∧ Function.Injective g ∧ ∀ u,
      g u ∈ Ioo 0 δ ∧ x+g u ∈ E ∧ Quiet b (f x) (f (x+g u)) ∧
      ∃ᶠ n in atTop, digit (f x) n ≠ digit (f (x+g u)) n := by
  let U := Iio (x+δ/2)
  let T := Ici x ∩ Cluster E f b x
  have hp : Preperfect T := branching hm h.image hx hb
  have he : (U ∩ T).Nonempty :=
    ⟨x,lt_add_of_pos_right x (half_pos hδ),self_mem_Ici,hm,⟨0,rfl⟩,fun n => by simp [changes]⟩
  obtain ⟨v,hr,hv,hi⟩ := (hp.open_inter (show IsOpen U from isOpen_Iio)).perfect_closure
    |>.exists_nat_bool_injection he.closure
  have hh (t) : v t ∈ E ∧ Quiet b (f x) (f (v t)) :=
    closure_minimal (show U ∩ T ⊆ {z ∈ E | Quiet b (f x) (f z)} from
      fun _ hz => ⟨hz.2.2.1,hz.2.2.2.2⟩) (closed_quiet hc ht hk b (f x)) (hr ⟨t,rfl⟩)
  have hi' : Function.Injective (f ∘ v) := by
    intro t s hts
    have hl := h.lower _ (hh t).1 _ (hh s).1
    exact hi (by simpa [show f (v t) = f (v s) from hts,sub_eq_zero] using hl)
  let A := range (fun p : ℕ × List ℕ => gaussWord p.2 (gaussMap^[p.1] (f x)))
  obtain ⟨w,hw,hw',hn⟩ := avoid ((show A.Countable from countable_range _).preimage hi')
  refine ⟨fun u => v (w u)-x,(hv.comp hw).sub continuous_const,fun s t hst =>
    hw' (hi (sub_left_inj.mp hst)),fun u => ?_⟩
  have hj : ¬ Joins (f x) (f (v (w u))) := by
    rintro ⟨n,he'⟩
    apply hn u
    refine ⟨(n,(word (f (v (w u))) n).val),?_⟩
    simpa only [Function.comp_apply,he'] using Point.prefix (h.image _ (hh (w u)).1) n
  have hz : v (w u) ∈ Icc x (x+δ/2) :=
    closure_minimal (show U ∩ T ⊆ Icc x (x+δ/2) from fun _ hz => ⟨hz.2.1,le_of_lt hz.1⟩)
      isClosed_Icc (hr ⟨w u,rfl⟩)
  have hne : x ≠ v (w u) := fun ee => hj ⟨0,congrArg f ee⟩
  rw [add_sub_cancel]
  refine ⟨⟨sub_pos.mpr (lt_of_le_of_ne hz.1 hne),by linarith only [hz.2,hδ]⟩,
    (hh _).1,(hh _).2,?_⟩
  exact fun hh' => hj (joins (h.image _ hm) (h.image _ (hh _).1)
    (hh'.mono fun _ h' => not_not.mp h'))

end
end Tidal.Echo
