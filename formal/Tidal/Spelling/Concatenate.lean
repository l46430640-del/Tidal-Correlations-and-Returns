import Tidal.Spelling.Flip

open Set Filter Topology Real MeasureTheory
namespace Tidal.Spelling
noncomputable section
open BianchiIX Entropy Deviation Crossover
open Fresh (spell)
open scoped ENNReal Classical

theorem split (u : ℕ → Bool) (n k : ℕ) :
    let p := mass u n * mass (fun i => u (n+i)) k
    mass u (n+k) ∈ Icc (p/48) (384*p) := by
  simp only [mass,spell_add,← mul_assoc]
  exact product _ _ (Fresh.measurable_spell ..)

private theorem append (u v : ℕ → Bool) (n m : ℕ) :
    ∃ w, tally w (n+m) = tally u n + tally v m ∧ mass u n * mass v m /48 ≤ mass w (n+m) := by
  let w (i : ℕ) := if i < n then u i else v (i-n)
  have hu : ∀ i < n, w i = u i := fun _ hi => if_pos hi
  have hv : (fun i => w (n+i)) = v := by
    funext i
    simp [w]
  refine ⟨w,by rw [tally_add,tally_eq hu,hv],?_⟩
  have hh := (split w n m).1
  have hm : mass w n = mass u n := by rw [mass,spell_eq hu]; rfl
  rwa [hm,hv] at hh

theorem peak_add (j k : ℕ) : peak (j+k) ∈ Icc (peak j * peak k /48) (384*(peak j * peak k)) := by
  constructor
  · obtain ⟨u,n,_,hj,_,hu⟩ := winner j
    obtain ⟨v,m,_,hk,_,hv⟩ := winner k
    obtain ⟨w,he,hl⟩ := append u v n m
    rw [hj,hk] at he
    rw [← hu,← hv]
    exact hl.trans (below he)
  obtain ⟨w,p,_,hp,_,hw⟩ := winner (j+k)
  obtain ⟨hl,he,_⟩ := stopped (show j ≤ tally w p by omega)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hl
  rw [hm,tally_add,he] at hp
  rw [← hw,hm]
  refine (split w _ _).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact mul_le_mul (below he) (below (Nat.add_left_cancel hp)) (positive ..).le (peak_pos j).le

def cost (k : ℕ) := -log (peak k)

theorem cost_add (j k : ℕ) :
    cost (j+k) ∈ Icc (cost j + cost k - log 384) (cost j + cost k + log 48) := by
  obtain ⟨hl,hu⟩ := peak_add j k
  have hj := peak_pos j
  have hk := peak_pos k
  have hl := log_le_log (by positivity) hl
  have hu := log_le_log (peak_pos _) hu
  rw [log_div (by positivity) (by norm_num),log_mul hj.ne' hk.ne'] at hl
  rw [log_mul (by norm_num) (by positivity),log_mul hj.ne' hk.ne'] at hu
  unfold cost
  constructor <;> linarith only [hl,hu]

theorem cost_bounds (k : ℕ) :
    cost k ∈ Icc (k*(2*log (20/13))-log 4) (k*(2*log (5/3))+log 4) := by
  obtain ⟨hl,hu⟩ := sharp_bounds k
  have hl := log_le_log (by positivity) hl
  have hu := log_le_log (peak_pos _) hu
  rw [log_div (by positivity) (by norm_num),log_pow,log_pow,Nat.cast_ofNat,log_div (by norm_num) (by norm_num)] at hl
  rw [log_mul (by norm_num) (by positivity),log_pow,log_pow,Nat.cast_ofNat,log_div (by norm_num) (by norm_num)] at hu
  rw [cost,log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num)]
  constructor <;> linarith only [hl,hu]

end
end Tidal.Spelling
