import Tidal.Bounds.Space

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Bounds
noncomputable section
open scoped NNReal

variable {α β : Type*} {s : Scale α} {t : Scale β} {i : α}
  {a b : ℝ}
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : α → X → E}

/-- Uniform holomorphic control on some disk of admissible radius. -/
structure Tame (s : Scale α) (f : α → X → E) : Prop where
  diff : ∀ᶠ z in (s.space X).l, DifferentiableAt ℂ (f z.1) z.2
  size : Bounded (s.space X) (fun z => f z.1 z.2)

namespace Tame

theorem uniform :
    Tame s f ↔ ∃ a b : ℝ, ∀ᶠ i in s.l, ∀ x : X, ‖x‖ < s.size a i →
      DifferentiableAt ℂ (f i) x ∧ ‖f i x‖ ≤ s.size b i := by
  constructor
  · rintro ⟨h, b,hb⟩
    obtain ⟨a,ha⟩ := Scale.uniform.mp (h.and hb)
    exact ⟨a,b,ha⟩
  · rintro ⟨a,b,ha⟩
    have hh : ∀ᶠ p in (s.space X).l, DifferentiableAt ℂ (f p.1) p.2 ∧
        ‖f p.1 p.2‖ ≤ s.size b p.1 := Scale.uniform.mpr ⟨a,ha⟩
    exact ⟨hh.mono fun _ h => h.1, b, hh.mono fun _ h => h.2⟩

theorem central (hf : Tame s f) : Bounded s (fun i => f i 0) :=
  hf.size.pull (s.center X)

theorem fixed (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] {u : α → E}
    (hu : Bounded s u) : Tame s (fun i (_ : X) => u i) :=
  ⟨.of_forall fun _ => differentiableAt_const _, hu.pull (s.fst X)⟩

theorem const (s : Scale α) (c : E) : Tame s (fun _ (_ : X) => c) :=
  fixed X (Bounded.const s _)

theorem base (s : Scale α) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    Tame s (fun _ (x : X) => x) :=
  ⟨.of_forall fun _ => differentiableAt_id,0,(s.small X 0).mono fun _ h => h.le⟩

theorem pull (hf : Tame s f) {p : β → α} (h : Over s t p) :
    Tame t (fun i => f (p i)) :=
  ⟨(h.space X).tends.eventually hf.diff,hf.size.pull (h.space X)⟩

theorem congr (hf : Tame s f) (h : ∀ᶠ z in (s.space X).l, f z.1 z.2 = g z.1 z.2) :
    Tame s g := by
  refine ⟨?_,hf.size.congr h⟩
  filter_upwards [hf.diff, Scale.uniform_near h] with z hd he
  exact (Filter.EventuallyEq.differentiableAt_iff he).mp hd

theorem add (hf : Tame s f) (hg : Tame s g) : Tame s (fun i x => f i x + g i x) :=
  ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.add h.2,hf.size.add hg.size⟩

theorem neg (hf : Tame s f) : Tame s (fun i x => -f i x) :=
  ⟨hf.diff.mono fun _ h => h.neg,hf.size.neg⟩

theorem sub (hf : Tame s f) (hg : Tame s g) : Tame s (fun i x => f i x - g i x) :=
  ⟨(hf.diff.and hg.diff).mono fun _ h => h.1.sub h.2,hf.size.sub hg.size⟩

theorem comp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {u : α → Y → X} (hf : Tame s f)
    (hu : ∀ᶠ p in (s.space Y).l, DifferentiableAt ℂ (u p.1) p.2)
    (h : ∀ᶠ p in (s.space Y).l, ‖u p.1 p.2‖ ≤ ‖p.2‖) :
    Tame s (fun i y => f i (u i y)) := by
  have hm := Scale.comp h
  exact ⟨((hm.tends.eventually hf.diff).and hu).mono fun p hp => hp.1.comp (f := u p.1) p.2 hp.2,
    hf.size.pull hm⟩

end Tame

section
variable {u v : α → X → ℂ}

theorem Tame.localFn (hu : Tame s u) :
    ∀ᶠ p in (s.space X).l, Jets.Local p.2 (u p.1) := Scale.uniform_near hu.diff

theorem Tame.mul (hu : Tame s u) (hv : Tame s v) : Tame s (fun i x => u i x * v i x) :=
  ⟨(hu.diff.and hv.diff).mono fun _ h => h.1.mul h.2, hu.size.mul hv.size⟩

theorem Tame.pow (hu : Tame s u) (n : ℕ) : Tame s (fun i x => u i x ^ n) :=
  ⟨hu.diff.mono fun _ h => h.pow _, hu.size.pow n⟩

end

end
end Tidal.Bounds
