import Tidal.Regularity.Curve
import Tidal.Pilot.Shape

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Regularity
noncomputable section
open scoped NNReal

open Stability Real
open scoped ContDiff ENat
variable {ι : Type} [Fintype ι] {E : System ι} {f g u : Point → Vec ι} {n k : ℕ}
  {A B t P e b C x : ℝ}
open Pilot
abbrev Launch := Plane × Plane
abbrev Jet (ι : Type) := Plane × ℝ × Plane × Vec ι
variable {H : Jet ι → Plane} {a b' : Launch} {α β : ℝ → Plane} {ε : ℝ}

def Orbit (H : Jet ι → Plane) (f : Point → Vec ι) (A B : ℝ) (a : Launch) (α : ℝ → Plane) :=
  α A = a.2 ∧ ∀ t ∈ Icc A B, HasDerivAt α (H (a.1,t,α t,f (t,α t 0))) t

def Uniform (A B e : ℝ) (g f : Point → Vec ι) :=
  ∀ t ∈ Icc A B, ∀ x, ‖g (t,x)-f (t,x)‖ ≤ e

/-- The reference field is evaluated at the comparison position.
This makes the field error an independent additive variable, with no
Lipschitz requirement whatsoever on the perturbed field. -/
def action (H : Jet ι → Plane) (f : Point → Vec ι) (z : Jet ι) :=
  H (z.1,z.2.1,z.2.2.1,f (z.2.1,z.2.2.1 0) + z.2.2.2)

theorem orbit_local (hH : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ f)
    (ha : Orbit H f A B a α) (hε : 0 < ε) :
    ∃ e > (0:ℝ), ∀ b : Launch, ‖b-a‖ ≤ e → ∀ g, Uniform A B e g f →
      ∀ β, Orbit H g A B b β → ∀ t ∈ Icc A B, ‖β t-α t‖ < ε := by
  let _ := FiniteDimensional.proper ℝ (Jet ι)
  let w : ℝ → Jet ι := fun t => (a.1,t,α t,0)
  have hc : ContinuousOn α (Icc A B) :=
    fun t ht => (ha.2 t ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc A B) :=
    continuousOn_const.prodMk (continuousOn_id.prodMk (hc.prodMk continuousOn_const))
  have hact : ContDiff ℝ ∞ (action H f) := by
    unfold action; fun_prop
  obtain ⟨L,hL⟩ := (hact.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hw).cthickening (r := 1))
  obtain ⟨e,he,h⟩ := tolerance_curve (ι := Fin 2) A B L.coe_nonneg hε
  refine ⟨e,he,fun b hb g hg β hβ => h (β-α) ?_ ?_ ?_⟩
  · rw [Pi.sub_apply,hβ.1,ha.1]
    exact (norm_snd_le (b-a)).trans hb
  · exact fun t ht => (hβ.2 _ ht).continuousAt.sub (ha.2 _ ht).continuousAt
  intro t ht ht₀ ht₁
  let z : Jet ι := (b.1,t,β t,g (t,β t 0)-f (t,β t 0))
  have hu := mem_image_of_mem w ht
  have hz : ‖z-w t‖ ≤ ‖(β-α) t‖ := by
    simp only [z,w,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,sub_zero,
      Pi.sub_apply,max_le_iff]
    exact ⟨(norm_fst_le (b-a)).trans (hb.trans ht₀),norm_nonneg _,le_rfl,
      (hg _ ht _).trans ht₀⟩
  have hn := (hL.norm_sub_le (Metric.closedBall_subset_cthickening hu 1
    (show z ∈ closedBall (w t) 1 by rw [mem_closedBall,dist_eq_norm]; exact hz.trans ht₁))
    (Metric.self_subset_cthickening _ hu)).trans (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
  refine ⟨_,(hβ.2 _ ht).sub (ha.2 _ ht),?_⟩
  simpa only [action,z,w,add_zero,add_sub_cancel] using hn

variable {K : Set Launch} {γ : Launch → ℝ → Plane}

theorem orbit_compact (hH : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ f)
    (hγ : ∀ a, Orbit H f A B a (γ a)) (hK : IsCompact K) (hε : 0 < ε) :
    ∃ e > (0:ℝ), ∀ b ∈ K, ∀ g, Uniform A B e g f →
      ∀ β, Orbit H g A B b β → ∀ t ∈ Icc A B, ‖β t-γ b t‖ < ε := by
  refine hK.induction_on (p := fun S => ∃ e > (0:ℝ), ∀ b ∈ S, ∀ g, Uniform A B e g f →
      ∀ β, Orbit H g A B b β → ∀ t ∈ Icc A B, ‖β t-γ b t‖ < ε)
    ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro S T hh ⟨e,he,h⟩
    exact ⟨e,he,fun b hb => h b (hh hb)⟩
  · rintro S T ⟨d,hd,hS⟩ ⟨e,he,hT⟩
    refine ⟨min d e,lt_min hd he,?_⟩
    rintro b (hb|hb) g hg
    · exact hS _ hb g (fun t ht x => (hg _ ht x).trans (min_le_left ..))
    · exact hT _ hb g (fun t ht x => (hg _ ht x).trans (min_le_right ..))
  intro a _
  obtain ⟨e,he,h⟩ := orbit_local hH hf (hγ a) (half_pos hε)
  refine ⟨ball a e,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ he),e,he,?_⟩
  intro b hb g hg β hβ t ht
  rw [mem_ball,dist_eq_norm] at hb
  have ht' : Uniform A B e f f := fun _ _ _ => by simpa using he.le
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ (γ a t)).trans_lt
    (by
      rw [dist_eq_norm,dist_eq_norm]
      linarith only [h b hb.le _ hg β hβ t ht,h b hb.le _ ht' _ (hγ b) t ht])

end
end Tidal.Regularity
