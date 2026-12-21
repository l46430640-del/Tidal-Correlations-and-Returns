import Tidal.Latitude.Inverse
import Tidal.Poles.Normal

open Set Filter Topology Metric MeasureTheory
namespace Tidal.Latitude
noncomputable section
open scoped NNReal

open Real Turn Shadow Tidal.Frame Tidal.Data Pulse Tides Residue
open scoped Classical
variable {a : Train} {i j : ℕ} {C τ t u v θ z d δ : ℝ}

variable {ι : Type} {s : Scale ι} {f : ι → ℝ} {x : s.K}

theorem read_shape (hf : Read s f x) (hx : 0 ≤ x) :
    Read s (fun i => Ranks.Kasner (f i)) (shape x) := by
  unfold Ranks.Kasner shape Pencil.index
  in_residue

theorem read_recover (hf : Read s f (shape x)) (hx : 1 < x)
    (hs : ∀ᶠ i in s.u, f i ∈ Icc (0:ℝ) 1) :
    Read s (fun i => recover (f i)) x ∧ ∀ᶠ i in s.u, f i ∈ Ioo (0:ℝ) 1 := by
  have he := hs.mono fun _ hi => decoded hi
  obtain ⟨r,hr⟩ := of_bound s (a := 1) (f := fun i => compact (f i))
    (he.mono fun _ hi => by rw [abs_of_nonneg hi.1.1]; exact hi.1.2)
  have hl := (Read.zero s).le hr (he.mono fun _ hi => hi.1.1)
  have hu := hr.le (Read.one s) (he.mono fun _ hi => hi.1.2)
  have hq := zero_lt_one.trans hx
  have h1 : 0 < 1/x := by positivity
  have h2 : 1/x < 1 := (div_lt_one hq).mpr hx
  have hi : shape r = shape (1/x) :=
    ((read_shape hr hl).eq hf (he.mono fun _ hi => hi.2)).trans (symmetry hq).symm
  have hj : r = 1/x := increasing.injOn ⟨hl,hu⟩ ⟨h1.le,h2.le⟩ hi
  subst r
  refine ⟨by simpa only [one_div_one_div] using! (Read.one s).div hr h1.ne',?_⟩
  have ha := increasing (left_mem_Icc.mpr zero_le_one) ⟨h1.le,h2.le⟩ h1
  have hb := increasing ⟨h1.le,h2.le⟩ (right_mem_Icc.mpr zero_le_one) h2
  rw [symmetry hq,show shape (0:s.K) = 0 by norm_num [shape,Pencil.index]] at ha
  rw [symmetry hq,show shape (1:s.K) = 1 by norm_num [shape,Pencil.index]] at hb
  exact (hf.positive ha).and (hf.lt (Read.one s) hb)

theorem tilt_axis (hθ : sin θ = 0) (z : ℝ) :
    tilt z θ = -cos θ ∧ spin z θ = 0 := by
  refine ⟨?_,by simp [spin,hθ]⟩
  have hh : cos θ ^ 2 = 1 := by linarith [sin_sq_add_cos_sq θ,congrArg (· ^ 2) hθ]
  rw [tilt,div_eq_iff (cone_pos _ _).ne',cone]
  linear_combination -sinh z*hh

def sense (a : Train) (i : ℕ) (t θ : ℝ) := cos θ = dir a i ∧ sin θ = 0 ∧ t ∈ arc a i

def signal (a : Train) (t θ : ℝ) := (S (pose a.o t θ)).re
def reading (a : Train) (t θ : ℝ) := recover (signal a t θ)

variable {A : ι → Train} {J : ι → ℕ} {T Θ : ι → ℝ} {m : Core s.K}

theorem read_window (e : Epoch s A J C) (p : Anchor s A J m)
    (hw : ∀ᶠ i in s.u, Window (A i) (J i) (T i) C)
    (hp : ∀ᶠ i in s.u, sense (A i) (J i) (T i) (Θ i)) :
    Read s (fun i => reading (A i) (T i) (Θ i)) m.q ∧
      ∀ᶠ i in s.u, signal (A i) (T i) (Θ i) ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h,z,_,_,hv,hb⟩ := central_window e p hw Θ
  have hz : z = 0 := hv.im.eq (Read.zero _) (hp.mono fun _ hi => (tilt_axis hi.2.1 _).2)
  subst z
  have hh : m.P*h = Zoom.Side.incoming.sign*|m.P| := by
    rw [Zoom.Side.sign,neg_one_mul]
    apply (p.P.mul hv.re).eq p.P.abs.neg
    filter_upwards [hp] with i hi
    rw [show (atPoint A T Θ i).h = -cos (Θ i) from (tilt_axis hi.2.1 _).1,hi.1,
      mul_neg,mul_comm,(orientation _ _).2.1]
    rfl
  have hr := (hb.invariant_read p.sweep).1
  rw [Zoom.Side.incoming.special p.sweep hh] at hr
  exact read_recover (x := m.q) hr.re p.sweep.ordered
    (hp.mono fun _ hi => (Poles.index (active hi.2.2) hi.2.1).2.2)

end
end Tidal.Latitude
