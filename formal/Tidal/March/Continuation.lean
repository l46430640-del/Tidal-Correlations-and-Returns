import Tidal.March.Comparison

open Set Filter Topology Real
namespace Tidal.March
noncomputable section
open scoped Classical ContDiff
open Stability

/-! Continuation uses only a priori bounds on compact time slabs.
One initial row determines an open interval of solutions. -/

variable {ι : Type} [Fintype ι] {E : Law ι} {f : Row ι} {u v : Field ι}
  {A t P B C δ : ℝ} {U V : Set ℝ} {p : Plane}

structure Run (E : Law ι) (P A : ℝ) (f : Row ι) (U : Set ℝ) (u : Field ι) : Prop
    extends Solves E P U u where
  region : IsOpen U
  interval : U.OrdConnected
  start : A ∈ U
  initial : slice u A = f

def Reached (E : Law ι) (P A : ℝ) (f : Row ι) (t : ℝ) :=
  ∃ U u, Run E P A f U u ∧ t ∈ U

theorem Solves.transport (s : Solves E P U u) (ho : IsOpen U)
    (he : ∀ p : Plane, p.1 ∈ U → v p = u p) : Solves E P U v := by
  have hh {p : Plane} (hp : p.1 ∈ U) : v =ᶠ[𝓝 p] u :=
    (continuous_fst.continuousAt.eventually (ho.mem_nhds hp)).mono fun q h => he q h
  refine ⟨fun hp => (s.smooth hp).congr_of_eventuallyEq (hh hp),?_,?_⟩
  · intro t ht x
    unfold slice
    rw [he _ ht,he _ ht]
    exact s.period ht x
  intro p hp
  unfold dt dx
  rw [he p hp,(hh hp).fderiv_eq]
  exact s.flow hp

theorem band_open (t δ : ℝ) : IsOpen (band t δ) := isOpen_lt (by fun_prop) continuous_const

theorem band_int (t δ : ℝ) : (band t δ).OrdConnected :=
  (convex_ball t δ).ordConnected

theorem band_self (t : ℝ) (hδ : 0 < δ) : t ∈ band t δ := by simpa [band]

theorem Run.same (h : Run E P A f U u) (g : Run E P A f V v) (hP : 0 < P)
    (hu : t ∈ U) (hv : t ∈ V) (x : ℝ) : u (t,x) = v (t,x) :=
  single hP h.toSolves g.toSolves (h.interval.uIcc_subset h.start hu)
    (g.interval.uIcc_subset g.start hv) (h.initial.trans g.initial.symm) x

theorem Run.attach (h : Run E P A f U u) (hP : 0 < P)
    (ht : t ∈ U) (g : Run E P t (slice u t) V v) :
    ∃ w, Run E P A f (U ∪ V) w := by
  let w (p : Plane) := if p.1 ∈ U then u p else v p
  have hu : Solves E P U w := h.toSolves.transport h.region fun _ hp => if_pos hp
  have hv : Solves E P V w := by
    apply g.toSolves.transport g.region
    intro p hp
    unfold w
    split
    · rename_i hq
      exact single hP h.toSolves g.toSolves (h.interval.uIcc_subset ht hq)
        (g.interval.uIcc_subset g.start hp) g.initial.symm _
    rfl
  have hm := IsPreconnected.union t ht g.start h.interval.isPreconnected g.interval.isPreconnected
  refine ⟨w,⟨⟨fun hp => hp.elim hu.smooth hv.smooth,
    fun hp => hp.elim hu.period hv.period,
    fun hp => hp.elim hu.flow hv.flow⟩,
      h.region.union g.region,hm.ordConnected,Or.inl h.start,?_⟩⟩
  rw [← h.initial]
  funext x
  exact if_pos h.start

theorem first_run (s : Start f B P) (E : Law ι) (A : ℝ) : Reached E P A f A := by
  obtain ⟨δ,hδ,h⟩ := local_solution E s.size
  obtain ⟨v,hv,h₁⟩ := h s A
  exact ⟨band A δ,v,⟨hv,band_open _ _,band_int _ _,band_self _ hδ,h₁⟩,band_self _ hδ⟩

def Bounded (E : Law ι) (P A : ℝ) (f : Row ι) :=
  ∀ R : ℝ, 0 < R → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {U u}, Run E P A f U u → ∀ t ∈ U, |t-A| ≤ R →
      ∀ x, ‖u (t,x)‖ ≤ C ∧ ‖dx u (t,x)‖ ≤ C

theorem Run.restart (h : Run E P A f U u) (hP : 0 < P) (ht : t ∈ U) (hc : 1 ≤ C)
    (hb : ∀ x, ‖u (t,x)‖ ≤ C ∧ ‖dx u (t,x)‖ ≤ C) : Start (slice u t) C P := by
  have hs : ContDiff ℝ ∞ (slice u t) := contDiff_iff_contDiffAt.mpr fun x =>
    (h.smooth (p := (t,x)) ht).comp x (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hP,hc,hs,h.period ht,?_⟩
  intro i hi x
  interval_cases i
  · rw [iteratedDeriv_zero]
    exact (hb x).1
  rw [iteratedDeriv_one,(h.toSolves.spatial ht x).deriv]
  exact (hb x).2

theorem reach (s : Start f B P) (h : Bounded E P A f) (t : ℝ) : Reached E P A f t := by
  let R := |t-A|+1
  obtain ⟨C,hC,hc⟩ := h R (by unfold R; positivity)
  obtain ⟨δ,hδ,hs⟩ := local_solution E hC
  have hn (n : ℕ) (y : ℝ) (hy : |y-A| ≤ R) (hn : |y-A| < n*δ) : Reached E P A f y := by
    induction n generalizing y with
    | zero => simp at hn; exact ((abs_nonneg _).not_gt hn).elim
    | succ n ih =>
      push_cast at hn
      have hh : ∃ z, Reached E P A f z ∧ |z-A| ≤ R ∧ |y-z| < δ := by
        by_cases hm : n = 0
        · subst n
          exact ⟨A,first_run s E A,by simp [R]; positivity,by simpa using hn⟩
        let z := A+(n:ℝ)/(n+1)*(y-A)
        have hp : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hm
        have he : |z-A| < n*δ := by
          unfold z
          rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : (0:ℝ) < n/(n+1)),div_mul_eq_mul_div,
            div_lt_iff₀ (by positivity)]
          nlinarith [mul_lt_mul_of_pos_left hn hp]
        have hb : |z-A| ≤ R := by
          apply le_trans _ hy
          unfold z
          rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : (0:ℝ) < n/(n+1))]
          exact mul_le_of_le_one_left (abs_nonneg _)
            ((div_le_one (by positivity)).mpr (by linarith))
        refine ⟨z,ih z hb he,hb,?_⟩
        rw [show y-z = (y-A)/(n+1) by unfold z; field_simp; ring,abs_div,
          abs_of_pos (by positivity : (0:ℝ) < n+1),div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨z,⟨U,u,hu,hz⟩,hb,he⟩ := hh
      obtain ⟨v,hv,hi⟩ := hs (hu.restart s.period hz hC (hc hu z hz hb)) z
      obtain ⟨w,hw⟩ := hu.attach s.period hz ⟨hv,band_open _ _,band_int _ _,band_self _ hδ,hi⟩
      exact ⟨_,w,hw,Or.inr he⟩
  obtain ⟨n,hz⟩ := exists_nat_gt (|t-A|/δ)
  exact hn n _ (by unfold R; linarith) ((div_lt_iff₀ hδ).mp hz)

theorem continuation (s : Start f B P) (h : Bounded E P A f) :
    ∃ v, Run E P A f univ v := by
  choose U u hu ht using reach s h
  let v (p : Plane) := u p.1 p
  have he (t : ℝ) (p : Plane) (hp : p.1 ∈ U t) : v p = u t p :=
    (hu p.1).same (hu t) s.period (ht _) hp _
  have hv (t) : Solves E P (U t) v := (hu t).toSolves.transport (hu t).region (he t)
  refine ⟨v,⟨⟨fun {p} _ => (hv p.1).smooth (ht _),
    fun {t} _ => (hv t).period (ht _),fun {p} _ => (hv p.1).flow (ht _)⟩,
      isOpen_univ,ordConnected_univ,mem_univ _,?_⟩⟩
  exact (hu A).initial

theorem prepare (hs : ContDiff ℝ ∞ f) (hP : 0 < P) (hp : Function.Periodic f P) :
    ∃ B, Start f B P := by
  obtain ⟨C,hC,h⟩ := bounded hs hp hP 0 1
  obtain ⟨D,hD,h'⟩ := bounded hs hp hP 1 C
  refine ⟨D,hP,hC.trans hD,hs,hp,fun i hi x => ?_⟩
  interval_cases i
  · exact (h x).trans hD
  exact h' x

end
end Tidal.March
