import Tidal.Watch.Protection
import Tidal.Watch.Uniform

open Set Filter Topology Real
namespace Tidal.Watch
noncomputable section
open BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-- On one inverse branch the gain in separation is exactly the
geometric mean of the two derivative magnitudes. -/
theorem magnification {x y : ℝ} {a : ℕ} (hx : Point x) (hy : Point y)
    (ha : Agree a x y) :
    |gaussMap^[a] x-gaussMap^[a] y| = exp ((sum x a+sum y a)/2)*|x-y| := by
  induction a with
  | zero => simp [sum]
  | succ a ih =>
    have h₁ := (hx.iter a).1.1
    have h₂ := (hy.iter a).1.1
    have hd : digit x a = digit y a := by
      rw [← hx.nat_digit,← hy.nat_digit,ha _ a.lt_succ_self]
    have he : gaussMap^[a+1] x-gaussMap^[a+1] y =
        -(gaussMap^[a] x-gaussMap^[a] y)/(gaussMap^[a] x*gaussMap^[a] y) := by
      have hv := hx.reciprocal a
      rw [hd] at hv
      rw [← sub_eq_iff_eq_add'.mpr hv,← sub_eq_iff_eq_add'.mpr (hy.reciprocal a)]
      field_simp
      ring
    have hs : (sum x (a+1)+sum y (a+1))/2 =
        (sum x a+sum y a)/2-log (gaussMap^[a] x*gaussMap^[a] y) := by
      unfold sum
      rw [birkhoffSum_succ,birkhoffSum_succ gaussMap _ _ y,log_mul h₁.ne' h₂.ne']
      unfold cost
      ring
    rw [he,abs_div,abs_neg,abs_of_pos (mul_pos h₁ h₂),ih (ha.mono a.le_succ),
      hs,exp_sub,exp_log (mul_pos h₁ h₂),div_mul_eq_mul_div]

theorem expansion_bounds {x y : ℝ} {a : ℕ} (hx : Point x) (hy : Point y)
    (ha : Agree a x y) :
    exp (time x a)*|x-y| ≤ |gaussMap^[a] x-gaussMap^[a] y| ∧
      |gaussMap^[a] x-gaussMap^[a] y| ≤ 4*exp (time x a)*|x-y| := by
  have h₁ := hx.logQ a
  have h₂ := hy.logQ a
  rw [← same_Q ha] at h₂
  rw [magnification hx hy ha,show (4:ℝ) = exp (log 2+log 2) by
    rw [exp_add,exp_log (by norm_num)]; norm_num,← exp_add]
  unfold time
  constructor <;> apply mul_le_mul_of_nonneg_right _ (abs_nonneg _) <;>
    rw [exp_le_exp] <;> linarith

/-- The radius ε Qₐ², with a polynomial factor in log(1/ε). -/
def radius (x ε : ℝ) (a : ℕ) (K : ℝ) :=
  exp (time x a-m ε+K*log (m ε))

/-- View the two records at any earlier marked event. -/
structure Bracket (x y ε : ℝ) (a : ℕ) (K : ℝ) : Prop where
  first : First (differs x y) (gap x y)
  before : a ≤ gap x y
  agree : Agree a x y
  stable : ∀ z ∈ ({x,y} : Set ℝ), ∀ r : ℝ,
    |r-gaussMap^[a] z| ≤ radius x ε a (-K) →
    Horizon.Matches (gaussMap^[a] z) r (gap x y-a)

variable {x y ε K : ℝ} {a : ℕ} {Y : ℝ → ℝ} {D : Set ℝ}

theorem Bracket.predict (h : Bracket x y ε a K) {p q : ℝ}
    (hp : |p-gaussMap^[a] x| ≤ radius x ε a (-K))
    (hq : |q-gaussMap^[a] y| ≤ radius x ε a (-K)) :
    First (differs p q) (gap x y-a) := by
  have ht := (h.stable _ (by simp : x ∈ ({x,y} : Set ℝ)) _ hp).2
  have hu := (h.stable _ (by simp : y ∈ ({x,y} : Set ℝ)) _ hq).2
  have he (j) (hj : j ≤ gap x y-a) : differs p q j ↔ differs x y (j+a) := by
    rw [differs,differs,(ht _ hj).1,(hu _ hj).1,Function.iterate_add_apply,
      Function.iterate_add_apply]
  refine ⟨(he _ le_rfl).mpr (by rw [Nat.sub_add_cancel h.before]; exact h.first.1),?_⟩
  exact fun j hj hd => h.first.2 _ (by omega) ((he j hj.le).mp hd)

theorem Shared.bracket (ht : Shared x Y D) :
    ∃ K > 0, ∀ᶠ ε in 𝓝[D] 0, ∀ a ≤ depth x ε, Bracket x (Y ε) ε a K := by
  obtain ⟨S,hr,hx,hy⟩ := ht.control
  obtain ⟨C,hC,hc⟩ := hr.guard
  let f := fun (_ : ℝ) (z : ℝ) (j : ℕ) => time z j + C*log (size j)
  have hu := ht.at_first (F := f) hC.le (Eventually.of_forall fun n _ _ z _ => by
    simp only [f,add_sub_cancel_left,abs_of_pos (mul_pos hC (log_size_pos n)),le_refl])
  obtain ⟨B,hB,hb⟩ := hu
  obtain ⟨_,_,ha⟩ := ht.locate
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hb,ha,ht.common,
    ht.base.logs.filter_mono (nhdsWithin_mono _ ht.positive)] with ε he hv hg hd hm a h
  have hq : time x a = time (Y ε) a := by rw [time,time,same_Q (hd.1.mono h)]
  refine ⟨hg.2,h.trans hg.1.1,hd.1.mono h,?_⟩
  intro z hz r he'
  have h' : z ∈ S ∧ time x a = time z a := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact ⟨hx,rfl⟩
    exact ⟨hy ε he,hq⟩
  apply hc _ h'.1 _ _ (h.trans hg.1.1) r
  refine he'.trans (exp_le_exp.mpr ?_)
  have hp := (abs_le.mp (hv z hz)).2
  unfold f at hp
  rw [h'.2]
  linarith only [hp,hm.1]

end
end Tidal.Watch
