import Tidal.Collar.Models

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Collar
noncomputable section
open scoped NNReal

open Bounds Weighted
open scoped ContDiff ENat
variable {α : Type*} {b : Window α} {f g u v : Family α} {d e k l : ℕ}
open Takeoff Realize
variable {a r : α → Piece} {δ : ℝ}

open Landing Real
variable {m : ℕ} {A s p d n g σ θ t : α → ℝ} {ν δ₀ G κ c R q : ℝ}
  {V L J : Set ℝ} {o : Turn.Orbit}

open LocalWave
variable {W : α → Wave}

variable {y τ D : ℕ → ℝ} {s₀ : Scale ℕ}

def parallel (b : Window α) (L : Set ℝ) : Window (α × ℝ) where
  s := Strip.clock b.s (fun _ => L)
  w i := b.w i.1
  pos _ := b.pos _
  tiny p := (Strip.base_over b.s fun _ => L).tends.eventually (b.tiny p)

def placed (o : Turn.Orbit) (κ ν c : ℝ) (m : ℕ) (q : ℝ) (J : Set ℝ)
    (t θ r C ε D δ B : ℝ) (W : Wave) (p : Piece) :=
  Local o κ ν c m (margin q) J m t θ r C ε W ∧ D < r ∧
    Patch (Landing.clock o κ t) D δ B (m-1) (trace W (Landing.clock o κ t))
      (base o ν c t θ) p

theorem place (h : Chosen o κ ν m q y τ s₀) (hl : IsCompact L) (hp : ∀ x ∈ L, sin x ≠ 0)
    (ho : IsOpen J) (hj : q ∈ J) (c : ℝ) (hδ : 0 < δ) (hd : ∀ i, 0 < D i)
    (hn : ∀ᶠ i in atTop, exp (-Landing.clock o κ (y i)) ≤ D i)
    (hw : ∀ p, ∀ᶠ i in s₀.l, D i ≤ s₀.size p i) :
    ∃ R B, 0 < R ∧ ∀ᶠ i in atTop, ∀ θ ∈ L, ∃ w p,
      placed o κ ν c m q J (y i) θ (s₀.size (-R) i) (s₀.size R i) (s₀.size (-1) i)
        (D i) δ (s₀.size B i) w p := by
  let w : Window ℕ := ⟨s₀,D,hd,hw⟩
  let u := parallel w L
  have hs := Strip.base_over s₀ fun _ => L
  have hr : Region u o κ ν m q (y ∘ Prod.fst) (τ ∘ Prod.fst) Prod.snd L := by
    have ha := h.actual
    rw [← h.index] at ha
    exact ⟨h.large,transfer h.data hs,hs.tends.eventually ha,hl,hp,
      Strip.during.mpr (.of_forall fun _ _ h => h)⟩
  obtain ⟨R,hR,h₀⟩ := h.uniform hl hp ho hj c m
  rw [← h.index] at h₀
  let _ : Nonempty Wave := ⟨⟨fun _ _ => 0,0⟩⟩
  let f := fun i : ℕ × ℝ => Local o κ ν c m (margin q) J m (y i.1) i.2
    (s₀.size (-R) i.1) (s₀.size R i.1) (s₀.size (-1) i.1)
  have hh : ∀ᶠ i in u.s.l, ∃ v, f i v := h₀
  have hv : available u o κ ν c m q J (y ∘ Prod.fst) Prod.snd R
      (fun i => Classical.epsilon (f i)) := hh.mono fun _ hi => Classical.epsilon_spec hi
  rw [← h.index] at hn
  obtain ⟨B,hB⟩ := hr.join hv (hs.tends.eventually hn) hδ
  refine ⟨R,B,hR,?_⟩
  rw [← h.index]
  exact (Strip.during.mp ((hv.and (narrow u (-R))).and hB)).mono fun _ hi θ hx =>
    ⟨_,_,(hi θ hx).1.1,(hi θ hx).1.2,(hi θ hx).2⟩

theorem per_width (h : Chosen o κ ν m q y τ s₀)
    (hd : ∀ᶠ i in atTop, D i ≤ exp (-Landing.clock o κ (y i)/2)) :
    ∀ p, ∀ᶠ i in s₀.l, D i ≤ s₀.size p i := by
  rw [← h.index] at hd
  intro p
  filter_upwards [hd,h.data.late.lower p (by norm_num : (0:ℝ) < 1/2)] with i hi hu
  rw [show -Landing.clock o κ (y i)/2 = -(1/2:ℝ)*Landing.clock o κ (y i) by ring] at hi
  exact hi.trans hu

end
end Tidal.Collar
