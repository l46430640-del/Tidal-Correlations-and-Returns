import Tidal.Sheets.Optical

open Set Filter Topology Real
namespace Tidal.Sheets
noncomputable section
open Turn Shadow Tidal.Frame Tidal.Data Residue Tides Pulse
open scoped Classical ContDiff

/-! b = false is the negative cut, b = true the positive cut. -/

def cut (b : Bool) (z : ℂ) := z.im = 0 ∧ if b then 1 < z.re else z.re < 0
def present (a : Train) (j : ℕ) (b : Bool) := j ≠ 0 ∧ (b = true → 1/2 < a.r j)
def face (a : Train) (j : ℕ) (b : Bool) (x t : ℝ) :=
  t ∈ arc a j ∧ cut b (S (pose a.o t x))
def time (a : Train) (j : ℕ) (b : Bool) (x : ℝ) :=
  Classical.epsilon (face a j b x)
def graph (a : Train) (j : ℕ) (b : Bool) (x : ℝ) :=
  epoch a.o (time a j b x)

variable {a : Train} {j : ℕ} {δ x y t u : ℝ} {b : Bool} {θ : ℝ → ℝ}

theorem event_of_cut {r : Polar} (he : cut b (S r)) : event r := by
  cases b
  · exact .inl he
  exact .inr he

theorem uniq (h : Through a j θ δ)
    (ht : face a j b (θ t) t) (hu : face a j b (θ u) u) : t = u := by
  cases b
  · exact h.single ht hu
  exact h.single_end ht hu

theorem still (h : Verified a j δ) (hx : δ ≤ |sin x|) :
    Through a j (fun _ => x) δ :=
  ⟨h,fun t _ => ⟨hx,0,by simp,by simpa using hasDerivAt_const t x⟩⟩

variable (h : Verified a j δ) (p : present a j b)
include h p

theorem occurrence (hx : δ ≤ |sin x|) : face a j b x (time a j b x) := by
  apply Classical.epsilon_spec
  cases b
  · exact ((still h hx).passage_once p.1).exists
  exact (((still h hx).end_once p.1).mpr (p.2 rfl)).exists

theorem face_iff (hx : δ ≤ |sin x|) : face a j b x t ↔ t = time a j b x :=
  ⟨fun ht => uniq (θ := fun _ => x) (still h hx) ht (occurrence h p hx),
    fun he => he.symm ▸ occurrence h p hx⟩

theorem interior (hx : δ ≤ |sin x|) :
    time a j b x ∈ Ioo (beginAt a j) (crest a j) := by
  have k := occurrence h p hx
  have he := event_of_cut k.2
  refine ⟨k.1.1.lt_of_ne ?_,(still h hx).interior k.1 he⟩
  intro hq
  have hl := (still h hx).endpoints
  have hh := hl.1 p.1
  rw [hq] at hh
  rcases he with hm|hm
  · obtain ⟨_,_,_,_,h₁⟩ := (still h hx).at_pass k.1 hm
    exact hh.not_ge h₁.1.le
  obtain ⟨_,_,_,_,_,h₁,_⟩ := (still h hx).at_end k.1 hm
  exact hh.not_ge (hl.2.1.trans h₁.1).le

end
end Tidal.Sheets
