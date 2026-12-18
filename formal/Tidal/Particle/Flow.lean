import Tidal.Particle.Bounds

open Set Filter Topology Real
namespace Tidal.Particle
noncomputable section
open Turn Tidal.Frame
open scoped Classical ContDiff

/-! Autonomous extension by the two particle variables. The
finite-time speed bound is independent of the incoming momentum. -/

open Sky Metric

abbrev Phase := State × Plane

def move (a : Mark) (p : Phase) := (sky p.1).drive a p.2
def joint (a : Mark) (p : Phase) := (State.field p.1,move a p)

theorem regular_h {k : WithTop ℕ∞} : ContDiff ℝ k State.h := by
  have hh := (contDiff_apply ℝ ℝ 4).comp (State.smooth (k := k))
  have hn : ContDiff ℝ k State.n := (contDiff_apply ℝ ℝ 3).exp
  have he : State.h = fun x => (4*State.n x-State.field x 4)/2 := by
    funext x
    simp [State.field,Matrix.cons_val]
  rw [he]
  exact ((contDiff_const.mul hn).sub hh).div_const _

theorem varying_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {f : E → Phase} (a : E → Mark) (hf : ContDiff ℝ k f)
    (hc : ContDiff ℝ k (fun z => (a z).c)) (hm : ContDiff ℝ k (fun z => (a z).m))
    (hk : ContDiff ℝ k (fun z => (a z).k)) :
    ContDiff ℝ k (fun z => move (a z) (f z)) := by
  have hR : ContDiff ℝ k (fun z : E => (sky (f z).1).R) :=
    ((contDiff_apply ℝ ℝ 0).comp hf.fst).neg.exp
  have hp : ContDiff ℝ k (fun z : E => (sky (f z).1).P) :=
    (contDiff_apply ℝ ℝ 2).comp hf.fst
  have hs : ContDiff ℝ k (fun z : E => (sky (f z).1).s) :=
    (contDiff_apply ℝ ℝ 1).comp hf.fst
  have hd : ContDiff ℝ k (fun z : E => (sky (f z).1).φ) :=
    ((contDiff_apply ℝ ℝ 4).comp hf.fst).exp
  have hh : ContDiff ℝ k (fun z : E => (sky (f z).1).H) := regular_h.comp hf.fst
  have hF : ContDiff ℝ k (fun z : E => (sky (f z).1).F ((f z).2 0)) := by
    unfold F cone
    fun_prop
  have hl : ContDiff ℝ k (fun z : E => (sky (f z).1).L (a z) ((f z).2 0)) := by
    unfold L Q
    fun_prop
  have hw : ContDiff ℝ k (fun z : E => (sky (f z).1).W (a z) ((f z).2 0) ((f z).2 1)) := by
    apply ContDiff.sqrt
    · unfold mass
      fun_prop
    · exact fun z => (add_pos_of_nonneg_of_pos (sq_nonneg _) (mass_pos (a z) _ (sky_good _))).ne'
  have he (z : E) : (sky (f z).1).W (a z) ((f z).2 0) ((f z).2 1) ≠ 0 := (W_pos (a z) _ _ (sky_good _)).ne'
  have hu : ContDiff ℝ k (fun z : E => (sky (f z).1).slope (a z) ((f z).2 0)) := by
    unfold Sky.slope J
    fun_prop
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [move,drive,force] <;> fun_prop (disch := exact he)

theorem regular_move (a : Mark) {k : WithTop ℕ∞} : ContDiff ℝ k (move a) :=
  varying_move (fun _ => a) contDiff_id contDiff_const contDiff_const contDiff_const

theorem smooth (a : Mark) {k : WithTop ℕ∞} : ContDiff ℝ k (joint a) :=
  (State.smooth.comp contDiff_fst).prodMk (regular_move a)

theorem continuous_cost (a : Mark) : Continuous (fun x => envelope a (sky x)) := by
  have hh := (regular_h (k := 1)).continuous
  unfold envelope cost weight C J sky State.φ State.R
  fun_prop

theorem confined (a : Mark) (x : Phase) : ODE.Confined (joint a) x := by
  intro B hb
  obtain ⟨K,hK,hb'⟩ := State.confined x.1 B hb
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (continuous_cost a).continuousOn
  refine ⟨K ×ˢ closedBall x.2 (|M| *B),hK.prod (isCompact_closedBall ..),?_⟩
  intro b ht f hf
  have ha : ODE.Arc State.field x.1 b (fun s => (f s).1) :=
    ⟨congrArg Prod.fst hf.init,fun s hs =>
      (ContinuousLinearMap.fst ℝ State Plane).hasFDerivAt.comp_hasDerivAt s (hf.trace s hs)⟩
  have hg (s : ℝ) (hs : s ∈ Icc 0 b) : (f s).1 ∈ K :=
    hb' s ⟨hs.1,hs.2.trans ht.2⟩ _ (ha.restrict hs.2)
  have hd (s : ℝ) (hs : s ∈ Icc 0 b) : HasDerivAt (fun u => (f u).2) (move a (f s)) s :=
    (ContinuousLinearMap.snd ℝ State Plane).hasFDerivAt.comp_hasDerivAt s (hf.trace s hs)
  have hs (s : ℝ) (hu : s ∈ Icc 0 b) : ‖deriv (fun t => (f t).2) s‖ ≤ |M| := by
    rw [(hd s hu).deriv]
    exact (speed_bound (sky_good _) _ _).trans
      ((le_abs_self _).trans ((hM _ (hg s hu)).trans (le_abs_self _)))
  have hw := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun s hu => (hd s hu).differentiableAt) hs (convex_Icc ..)
    (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [hf.init,sub_zero,Real.norm_of_nonneg ht.1] at hw
  exact ⟨hg _ (right_mem_Icc.mpr ht.1),by
    rw [mem_closedBall,dist_eq_norm]
    exact hw.trans (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))⟩

def flow (a : Mark) (t : ℝ) (p : Phase) :=
  (ODE.ray (smooth a) (confined a p)).choose t

@[simp] theorem flow_zero (a : Mark) (p : Phase) : flow a 0 p = p :=
  (ODE.ray (smooth a) (confined a p)).choose_spec.1

variable {t s : ℝ} {o : Orbit} {a : Mark}

theorem dflow (a : Mark) (p : Phase) (ht : 0 ≤ t) :
    HasDerivAt (fun u => flow a u p) (joint a (flow a t p)) t :=
  (ODE.ray (smooth a) (confined a p)).choose_spec.2 _ ht

theorem arc (a : Mark) (p : Phase) (t : ℝ) : ODE.Arc (joint a) p t (fun u => flow a u p) :=
  ⟨flow_zero a p, fun _ hu => dflow _ _ hu.1⟩

theorem flow_add (a : Mark) (p : Phase) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    flow a (s+t) p = flow a s (flow a t p) := by
  have ha : ODE.Arc (joint a) (flow a t p) s (fun u => flow a (u+t) p) := by
    refine ⟨by simp,fun u hu => ?_⟩
    exact HasDerivAt.comp_add_const u t (f := fun v => flow a v p) (dflow _ _ (add_nonneg hu.1 ht))
  exact ha.unique (arc ..) (smooth a) (right_mem_Icc.mpr hs)

theorem projection (a : Mark) (p : Phase) (ht : 0 ≤ t) :
    (flow a t p).1 = Flux.flow t p.1 :=
  State.unique (x := p.1) (f := fun u => (flow a u p).1) (g := fun u => Flux.flow u p.1)
    (by simp) (by simp) (fun u hu =>
      (ContinuousLinearMap.fst ℝ State Plane).hasFDerivAt.comp_hasDerivAt u (dflow a p hu))
    (fun _ hu => Flux.dflow _ hu) (show t ∈ Ici 0 from ht)

theorem flow_inj (a : Mark) (ht : 0 ≤ t) : Function.Injective (flow a t) := by
  intro p q he
  have hp := arc a p t
  have hq := arc a q t
  have hc := (isCompact_Icc.image_of_continuousOn hp.cont).union
    (isCompact_Icc.image_of_continuousOn hq.cont)
  obtain ⟨K,hK⟩ := (smooth a (k := 1)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have h := ODE_solution_unique_of_mem_Icc_left (v := fun _ => joint a) (s := fun _ =>
    (fun u => flow a u p) '' Icc 0 t ∪ (fun u => flow a u q) '' Icc 0 t) (fun _ _ => hK) hp.cont
    (fun _ hu => (dflow _ _ hu.1.le).hasDerivWithinAt)
    (fun _ hu => Or.inl (mem_image_of_mem _ (Ioc_subset_Icc_self hu))) hq.cont
    (fun _ hu => (dflow _ _ hu.1.le).hasDerivWithinAt)
    (fun _ hu => Or.inr (mem_image_of_mem _ (Ioc_subset_Icc_self hu))) he
  simpa using h (left_mem_Icc.mpr ht)

def sheet (a : Mark) (x : State) (t : ℝ) (p : Plane) := (flow a t (x,p)).2

@[simp] theorem sheet_zero (a : Mark) (x : State) (p : Plane) : sheet a x 0 p = p := by
  simp [sheet]

theorem sheet_inj (a : Mark) (x : State) (ht : 0 ≤ t) : Function.Injective (sheet a x t) := by
  intro p q he
  have hh : flow a t (x,p) = flow a t (x,q) := Prod.ext (by rw [projection _ _ ht,projection _ _ ht]) he
  exact congrArg Prod.snd (flow_inj a ht hh)

theorem sheet_add (a : Mark) (x : State) (p : Plane) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    sheet a x (s+t) p = sheet a (Flux.flow t x) s (sheet a x t p) := by
  rw [sheet,flow_add a _ hs ht,← show (flow a t (x,p)).1 = Flux.flow t x from projection a _ ht]
  rfl

/-- No stochastic hypothesis is needed for a trajectory. -/
structure Flight (o : Orbit) (a : Mark) (p : ℝ → Plane) : Prop where
  zero : o.a = 0
  law : ∀ t, 0 ≤ t → HasDerivAt p ((back o t).drive a (p t)) t

def path (o : Orbit) (a : Mark) (p : Plane) (t : ℝ) := sheet a (State.chart o 0) t p

@[simp] theorem path_zero (o : Orbit) (a : Mark) (p : Plane) : path o a p 0 = p :=
  sheet_zero ..

theorem flies (h0 : o.a = 0) (a : Mark) (p : Plane) : Flight o a (path o a p) := by
  refine ⟨h0,fun t ht => ?_⟩
  have hd := (ContinuousLinearMap.snd ℝ State Plane).hasFDerivAt.comp_hasDerivAt t
    (dflow a (State.chart o 0,p) ht)
  have he : (flow a t (State.chart o 0,p)).1 = State.chart o t := by
    rw [projection _ _ ht]
    exact Flux.path h0 rfl ht
  change HasDerivAt (path o a p) (move a (flow a t (State.chart o 0,p))) t at hd
  rw [move,he,from_chart (h0.le.trans ht)] at hd
  exact hd

namespace Flight

variable {p : ℝ → Plane} (h : Flight o a p)
include h

theorem eq (ht : 0 ≤ t) : p t = path o a (p 0) t := by
  have ha : ODE.Arc (joint a) (State.chart o 0,p 0) t (fun s => (State.chart o s,p s)) := by
    refine ⟨rfl,fun s hs => ?_⟩
    have hv := h.zero.le.trans hs.1
    rw [joint,move,from_chart hv]
    exact (State.chart_deriv o hv).prodMk (h.law s hs.1)
  exact congrArg Prod.snd (ha.unique (arc ..) (smooth a) (right_mem_Icc.mpr ht))

theorem angular (ht : 0 ≤ t) : HasDerivAt (fun s => p s 0)
    (o.R t*(p t 1/(back o t).W a (p t 0) (p t 1))) t := hasDerivAt_pi.mp (h.law _ ht) 0

theorem momentum (ht : 0 ≤ t) : HasDerivAt (fun s => p s 1)
    (o.R t*(back o t).force a (p t 0) (p t 1)-(back o t).L a (p t 0)*o.φ t) t :=
  hasDerivAt_pi.mp (h.law _ ht) 1

theorem causal {C : ℝ} (hT : Data.Tail o C) : Data.Path o (fun t => p t 0) := by
  apply Data.path hT
  intro t ht
  exact ⟨_,h.angular (h.zero.ge.trans ht),(speed_lt a (back_good ht) (p t)).le⟩

end Flight

end
end Tidal.Particle
