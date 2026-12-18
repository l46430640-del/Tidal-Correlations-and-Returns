import Tidal.Science.Digits

open Set Filter Topology Real
namespace Tidal.Letter
noncomputable section
open Turn Shadow Pulse BianchiIX MeasureTheory Entropy Deviation Crossover
open scoped ENNReal Classical

/-! The same exceptional set covers every choice of the tests in
the Letter, including all thresholds of the unbounded readings. -/

variable {A C x y z τ ε L : ℝ} {D : Set ℝ} {Y : ℝ → ℝ}
variable (b : Logbook A C x) (c : Logbook A C y) (d : Logbook A C x)
variable {s t : Ranks.Alignment} {M : ℝ}

theorem PairData.ranks (p : PairData x y) (hs : Matching s t) {F : Pair → ℝ}
    (hm : Measurable F) (hf : ∀ z, |F z| ≤ M)
    (ha : ∀ᵐ z ∂area, ContinuousAt F z) (hd : ∀ᵐ z ∂phase, ContinuousAt F (z,z)) :
    Tendsto (Ranks.mean F b.rank d.rank s s) atTop (𝓝 (∫ z, F (z,z) ∂phase)) ∧
    Tendsto (Ranks.mean F b.rank c.rank s t) atTop (𝓝 (∫ z, F z ∂area)) :=
  ⟨p.continuous.diag_limit b.follows d.follows ⟨hs.left,hs.left,fun _ => rfl,hs.few⟩ hm hf hd,
    p.continuous.area_limit b.follows c.follows hs hm hf ha⟩

theorem PairData.finite (p : PairData x y) (hs : Matching s t)
    {k : ℕ} {F : Ranks.Window k → ℝ} (hm : Measurable F) (hf : ∀ z, |F z| ≤ M)
    (ha : ∀ᵐ z ∂Ranks.blocks invariant k, ContinuousAt F z)
    (hd : ∀ᵐ z ∂Ranks.blocks Ranks.diagonal k, ContinuousAt F z) :
    Tendsto (Ranks.average F b.rank d.rank s s) atTop (𝓝 (∫ z, F z ∂Ranks.blocks Ranks.diagonal k)) ∧
    Tendsto (Ranks.average F b.rank c.rank s t) atTop (𝓝 (∫ z, F z ∂Ranks.blocks invariant k)) :=
  ⟨(p.continuous.diag ⟨hs.left,hs.left,fun _ => rfl,hs.few⟩).blocks_limit
    b.follows d.follows hm hf hd,
    (p.continuous.along hs).blocks_limit b.follows c.follows hm hf ha⟩

def together (f g : ℕ → Prop) (N : ℕ) :=
  (∑ i ∈ Finset.range N, if f i ∧ g i then (1:ℝ) else 0)/N

def Logbook.above (u : ℝ) (i : ℕ) := u < number b.a b.θ (b.w.bit i)
def Logbook.twice (i : ℕ) := b.word i = true ∧ b.word (i+1) = true
def Logbook.marked (i : ℕ) := 2 ≤ b.length i ∧ b.length (i+1) = 1

theorem Logbook.height (i : ℕ) :
    Ranks.height (b.reading i) = number b.a b.θ (b.w.bit i) :=
  (Ranks.decoded (b.record.bit i).2.2).2

theorem average_eq {k : ℕ} (P : Ranks.Pattern k) {f g : ℕ → Prop}
    {X Y : ℕ → ℝ} (hf : ∀ i, P.test (fun j => X (i+j)) ↔ f i)
    (hg : ∀ i, P.test (fun j => Y (i+j)) ↔ g i) :
    Ranks.average (Ranks.occurs P P) X Y Ranks.allEntries Ranks.allEntries = together f g := by
  funext n
  simp only [Ranks.average,Ranks.occurs,Ranks.sample,Ranks.all_indices,hf,hg,
    show (Ranks.allEntries n).card = n from Finset.card_range _,together]

theorem PairData.excursions (p : PairData x y) {u : ℝ} (hu : 1 < u) :
    Tendsto (together (b.above u) (d.above u)) atTop (𝓝 (Ranks.tail u)) ∧
    Tendsto (together (b.above u) (c.above u)) atTop (𝓝 (Ranks.tail u^2)) := by
  have hh {x : ℝ} (r : Logbook A C x) (i : ℕ) :
      (Ranks.excursion hu).test (fun j => r.reading (i+j)) ↔ r.above u i := by
    simp only [Ranks.excursion,Fin.val_zero,Nat.add_zero,r.height,Logbook.above]
  have h := Ranks.extreme p.continuous b.follows d.follows c.follows Ranks.all_matched hu
  dsimp only at h
  rwa [average_eq _ (hh b) (hh d),average_eq _ (hh b) (hh c)] at h

def sequence (x : ℝ) (i : ℕ) := gaussMap^[i] x

theorem successive (i : ℕ) :
    Ranks.successive.test (fun j => sequence x (i+j)) ↔ b.twice i := by
  simp only [Ranks.successive,sequence,Logbook.twice,b.word_eq,bits,bit,Fin.val_zero,
    Fin.val_one,Nat.add_zero,decide_eq_true_iff]

theorem PairData.memory (p : PairData x y) :
    Tendsto (together b.twice d.twice) atTop (𝓝 Ranks.memory) ∧
    Tendsto (together b.twice c.twice) atTop (𝓝 (Ranks.memory^2)) := by
  have h := Ranks.change p.continuous (Ranks.exact_phase x) (Ranks.exact_phase x)
    (Ranks.exact_phase y) Ranks.all_matched Ranks.successive
  have hb := successive b
  have hd := successive d
  have hc := successive c
  unfold sequence at hb hd hc
  rwa [average_eq _ hb hd,average_eq _ hb hc,
    Ranks.successive_prob] at h

theorem selected_digit (hx : Point x) (i : ℕ) :
    2 ≤ digit x i ↔ sequence x i < 1/2 := by
  simpa only [Nat.cast_ofNat,digit,Function.iterate_zero_apply] using!
    Ranks.digit_iff (hx.iter i) (by decide : 0 < 2)

theorem strong (hx : Point x) (i : ℕ) :
    Ranks.strong.test (fun j => sequence x (i+j)) ↔ b.marked i := by
  have hn : sequence x (i+1) ≠ 1/2 := by
    intro he
    apply (hx.iter (i+1)).2
    exact ⟨1/2,by push_cast; exact he.symm⟩
  have ht : sequence x (i+1) < 1 := (hx.iter _).1.2
  have hp : 1 ≤ digit x (i+1) := by rw [← hx.nat_digit]; exact (Entropy.digits x (i+1)).pos
  simp only [Ranks.strong,Fin.val_zero,Fin.val_one,Nat.add_zero,Set.mem_Ioo,ht,and_true,
    Logbook.marked,b.digits,selected_digit hx i]
  apply and_congr_right
  intro _
  have he := selected_digit hx (i+1)
  have hh := hn.lt_or_gt
  exact ⟨fun h => by have := mt he.mp h.not_gt; omega,fun h => hh.resolve_left
    (fun hs => by have := he.mpr hs; omega)⟩

theorem PairData.band (p : PairData x y) :
    Tendsto (together b.marked d.marked) atTop (𝓝 Ranks.share) ∧
    Tendsto (together b.marked c.marked) atTop (𝓝 (Ranks.share^2)) := by
  have h := Ranks.marked_eras p.continuous (Ranks.exact_phase x) (Ranks.exact_phase x)
    (Ranks.exact_phase y) Ranks.all_matched
  have hb := strong b p.continuous.valid.1
  have hd := strong d p.continuous.valid.1
  have hc := strong c p.continuous.valid.2
  unfold sequence at hb hd hc
  rwa [average_eq _ hb hd,average_eq _ hb hc] at h

end
end Tidal.Letter
