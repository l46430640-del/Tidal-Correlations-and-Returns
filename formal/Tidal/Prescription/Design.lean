import Tidal.Prescription.Grid

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Prescription
noncomputable section
open scoped NNReal

open Real Mosaic
open scoped ENNReal
variable {P x y z κ θ ε w r d : ℝ} {f : ℝ → ℝ} {S U K J : Set ℝ} {e : ℝ≥0∞}
  {N : ℕ} {i j : Fin N}
variable {u : Option (Set ℝ)} {q : ℝ} {a b : Fin N → ℝ} {Z : Fin N → Option (Set ℝ)}

/-- Zero denotes a radial assignment. Positive values are Kasner targets. -/
structure Profile (f : ℝ → ℝ) : Prop where
  measurable : AEMeasurable f volume
  range : ∀ x, f x = 0 ∨ 1 ≤ f x

def Fits (q ε : ℝ) (u : Option (Set ℝ)) :=
  (q = 0 ∧ u = none) ∨ (1 ≤ q ∧ ∃ J, u = some J ∧ ∀ b ∈ J, |b-q| < ε)

def Available (u : Option (Set ℝ)) :=
  ∀ J, u = some J → IsOpen J ∧ ∃ q ∈ J, 1 < q

def window (q ε : ℝ) : Option (Set ℝ) :=
  if q = 0 then none else some (ball q (ε/2))

theorem window_open (hf : Profile f) (hε : 0 < ε) (x : ℝ) : Available (window (f x) ε) := by
  intro J hj
  rcases hf.range x with hx|hx
  · simp [window,hx] at hj
  rw [window,if_neg (one_pos.trans_le hx).ne'] at hj
  cases Option.some.inj hj
  refine ⟨isOpen_ball,f x+ε/4,?_,by linarith⟩
  rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity)]
  linarith

theorem window_fits (hf : Profile f) (h : dist (f y) (f x) < min 1 (ε/2)) :
    Fits (f y) ε (window (f x) ε) := by
  rw [Real.dist_eq,lt_min_iff] at h
  rcases hf.range x with hx|hx <;> rcases hf.range y with hy|hy
  · exact .inl ⟨hy,if_pos hx⟩
  · linarith only [hx,hy,(abs_lt.mp h.1).2]
  · linarith only [hx,hy,(abs_lt.mp h.1).1]
  refine .inr ⟨hy,_,if_neg (one_pos.trans_le hx).ne',fun b hb => ?_⟩
  rw [mem_ball,Real.dist_eq] at hb
  linarith only [hb,h.2,abs_sub_le b (f x) (f y),abs_sub_comm (f x) (f y)]

structure Design (P r ε : ℝ) (U K : Set ℝ) (f : ℝ → ℝ)
    (a b : Fin N → ℝ) (Z : Fin N → Option (Set ℝ)) : Prop where
  margin : 0 < r
  room : Room P r a b
  usable : ∀ i, band a b r i ⊆ U
  targets : ∀ i, Available (Z i)
  compact : IsCompact K
  inside : K ⊆ Ico 0 P
  assign : ∀ x ∈ K, ∃ i, x ∈ Icc (a i+4*r) (b i-4*r) ∧ Fits (f x) ε (Z i)

theorem Design.admits (h : Design P r ε U K f a b Z) (hu : U ⊆ good κ θ) (i : Fin N) :
    admissible κ θ (a i) (b i) (Z i) := by
  refine fun J hj => ⟨fun x hx => hu (h.usable i ?_),h.targets i J hj⟩
  exact ⟨by linarith [hx.1,h.margin],by linarith [hx.2,h.margin]⟩

theorem arrange (hp : 0 < P) (hf : Profile f) (ho : IsOpen U) (hε : 0 < ε) (he : e ≠ 0) :
    ∃ (n : ℕ) (r : ℝ) (K : Set ℝ) (a b : Fin n → ℝ) (Z : Fin n → Option (Set ℝ)),
      Design P r ε U K f a b Z ∧ volume ((Ico 0 P ∩ U) \ K) ≤ e := by
  classical
  have hm : volume (Ico 0 P ∩ U) < ⊤ :=
    (measure_mono inter_subset_left).trans_lt (measure_Ico_lt_top ..)
  obtain ⟨S,hs,hc,hu,hv⟩ := almost (measurableSet_Ico.inter ho.measurableSet)
    hm.ne hf.measurable (ENNReal.half_pos he).ne'
  obtain ⟨d,hd,hd'⟩ := hc.exists_cthickening_subset_open ho (hs.trans inter_subset_right)
  obtain ⟨d',hd₁,hF⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hu) _ (lt_min one_pos (half_pos hε))
  obtain ⟨N,w,hw,hw₁,hn⟩ := narrow hp (lt_min hd hd₁)
  obtain ⟨K,hK,hk,hv',r,hr,ht,hL⟩ := margin hw hn hc (hs.trans inter_subset_left)
    (ENNReal.half_pos he).ne'
  let I := {i : Fin N // ∃ x ∈ S, x ∈ tile w i}
  let n := Fintype.card I
  let E : Fin n ≃ I := (Fintype.equivFin I).symm
  let c : Fin n → Fin N := fun i => (E i).1
  choose u hu₀ hu₁ using fun i : Fin n => (E i).2
  let a (i) := left w (c i)+5*r
  let b (i) := right w (c i)-5*r
  have hc' : Function.Injective c := Subtype.val_injective.comp E.injective
  refine ⟨n,r,K,a,b,fun i => window (f (u i)) ε,
    ⟨hr,room hp hw hn hr ht c hc',?_,fun _ => window_open hf hε _,hk,
      hK.trans (hs.trans inter_subset_left),?_⟩,smaller hv hv'⟩
  · intro i y hy
    have hy' : y ∈ tile w (c i) := by
      simp only [band,a,b,mem_Icc] at hy
      exact ⟨by linarith only [hy.1,hr],by linarith only [hy.2,hr]⟩
    apply hd'
    apply closedBall_subset_cthickening (hu₀ i) d
    exact mem_closedBall.mpr ((close hy' (hu₁ i)).trans (hw₁.le.trans (min_le_left ..)))
  intro y hy
  obtain ⟨i,hi⟩ := hL y hy
  have hg : y ∈ tile w i := ⟨by linarith only [hi.1,hr],by linarith only [hi.2,hr]⟩
  obtain ⟨j,hj⟩ := E.surjective ⟨i,y,hK hy,hg⟩
  have he' : c j = i := congrArg Subtype.val hj
  refine ⟨j,?_,window_fits hf (hF y (hK hy) _ (hu₀ j) ?_)⟩
  · simp only [a,b,he',mem_Icc]
    constructor <;> linarith only [hi.1,hi.2]
  exact (close (he' ▸ hg : y ∈ tile w (c j)) (hu₁ j)).trans_lt (hw₁.trans_le (min_le_right ..))

theorem design (hp : 0 < P) (hf : Profile f) (κ θ : ℝ) (hε : 0 < ε) (he : e ≠ 0) :
    ∃ (n : ℕ) (r : ℝ) (K : Set ℝ) (a b : Fin n → ℝ) (Z : Fin n → Option (Set ℝ)),
      Design P r ε (good κ θ) K f a b Z ∧ volume (Ico 0 P \ K) ≤ e := by
  obtain ⟨n,r,K,a,b,Z,h,hv⟩ := arrange hp hf (open_good κ θ) hε (ENNReal.half_pos he).ne'
  exact ⟨n,r,K,a,b,Z,h,smaller ((measure_mono (t := (good κ θ)ᶜ)
    (fun _ hx hh => hx.2 ⟨hx.1,hh⟩)).trans ((poles ..).trans_le bot_le)) hv⟩

end
end Tidal.Prescription
