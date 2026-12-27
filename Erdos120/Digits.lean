module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! Sparse real expansions with a blank base-b digit between consecutive slots. -/

@[expose] public section
noncomputable section
namespace Erdos120

open Finset

variable {b : ℕ} {ι : Type*}

def scale (b n : ℕ) : ℝ := ((b : ℝ)^2)^n

def slot (b n : ℕ) : ℝ := 1 / scale b n

def series (b : ℕ) (S : Finset ι) (level value : ι → ℕ) : ℝ :=
  ∑ i ∈ S, (value i : ℝ) * slot b (level i)

theorem slot_add (b i j : ℕ) : slot b (i + j) = slot b i * slot b j := by
  simp [slot, scale, pow_add, mul_comm]

theorem slot_scale (hb : 2 ≤ b) {i j : ℕ} (h : i ≤ j) :
    scale b i * slot b j = slot b (j - i) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  nth_rw 1 [← Nat.add_sub_of_le h]
  rw [slot_add, ← mul_assoc]
  have hs : 0 < scale b i := by unfold scale; positivity
  simp [slot, hs.ne']

theorem slot_pos (hb : 2 ≤ b) (n : ℕ) : 0 < slot b n := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  unfold slot scale
  positivity

private theorem one_step (hb : 2 ≤ b) {d : ℕ} (hd : d < b) (j : ℕ) :
    (d : ℝ) * slot b (j+1) ≤ slot b j / 3 - slot b (j+1) / 3 := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hd' : (d : ℝ) + 1 ≤ b := by exact_mod_cast hd
  have hb0 : 0 < (b : ℝ) := by linarith
  unfold slot scale
  rw [pow_succ]
  field_simp
  nlinarith

theorem series_bounds (hb : 2 ≤ b) {S : Finset ι} {L d : ι → ℕ}
    (hinj : Set.InjOn L S) (hpos : ∀ i ∈ S, 0 < L i) (hd : ∀ i ∈ S, d i < b) :
    0 ≤ series b S L d ∧ series b S L d < 1/3 := by
  let g := fun j => slot b j / 3
  refine ⟨sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (slot_pos hb _).le, ?_⟩
  calc
    series b S L d ≤ ∑ j ∈ range (S.sup L), (g j - g (j+1)) := by
      apply sum_le_sum_of_injOn (fun i => L i - 1)
      · intro i hi j hj he
        have := hpos i hi
        have := hpos j hj
        exact hinj hi hj (by dsimp at he; omega)
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        have := hpos i hi
        have := le_sup (f := L) hi
        exact mem_range.mpr (by omega)
      · intro i hi
        have hs := one_step hb (hd i hi) (L i - 1)
        dsimp [g]
        rw [Nat.sub_add_cancel (hpos i hi)] at hs ⊢
        exact hs
      · intro j _ _
        simpa [g] using one_step hb (show 0 < b by omega) j
    _ = g 0 - g (S.sup L) := sum_range_sub' g _
    _ < 1/3 := by
      have : 0 < g (S.sup L) := div_pos (slot_pos hb _) (by norm_num)
      have : g 0 = 1/3 := by simp [g, slot, scale]
      linarith

/-- At a given magnification, retain the integer digit before reduction modulo
`b`. The strict remainder bound permits the addition of three expansions. -/
def ShowsDigit (b : ℕ) (z : ℝ) (d : ℕ) : Prop :=
  ∃ k : ℕ, ∃ r : ℝ, 0 ≤ r ∧ r < 1/3 ∧ z = ↑(b * k + d) + r

theorem ShowsDigit.sum3 {z₁ z₂ z₃ : ℝ} {d₁ d₂ d₃ : ℕ}
    (h₁ : ShowsDigit b z₁ d₁) (h₂ : ShowsDigit b z₂ d₂) (h₃ : ShowsDigit b z₃ d₃) :
    ⌊z₁ + z₂ + z₃⌋₊ % b = (d₁ + d₂ + d₃) % b := by
  obtain ⟨k₁, r₁, h₁, h₁', rfl⟩ := h₁
  obtain ⟨k₂, r₂, h₂, h₂', rfl⟩ := h₂
  obtain ⟨k₃, r₃, h₃, h₃', rfl⟩ := h₃
  refine Eq.trans (congrArg (· % b) ?_) (Nat.mul_add_mod b (k₁+k₂+k₃) (d₁+d₂+d₃))
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  constructor <;> linarith

theorem ShowsDigit.read {z : ℝ} {d : ℕ} (h : ShowsDigit b z d) :
    ⌊z⌋₊ % b = d % b := by
  have h0 : ShowsDigit b 0 0 := ⟨0, 0, le_rfl, by norm_num, by simp⟩
  simpa using h.sum3 h0 h0

private theorem past (hb : 2 ≤ b) {n : ℕ} {S : Finset ι} {L : ι → ℕ}
    (d : ι → ℕ) (h : ∀ i ∈ S, L i < n) :
    ∃ k : ℕ, scale b n * series b S L d = ↑(b * k) := by
  refine ⟨∑ i ∈ S, b * (b^2)^(n - L i - 1) * d i, ?_⟩
  unfold series
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hn : n = L i + ((n - L i - 1) + 1) := by have := h i hi; omega
  unfold slot scale
  nth_rw 1 [hn]
  rw [pow_add, pow_succ]
  field_simp
  ring

theorem series_digit (hb : 2 ≤ b) {S : Finset ι} {L d : ι → ℕ} {n a : ℕ}
    (hinj : Set.InjOn L S) (hd : ∀ i ∈ S, d i < b)
    (hget : ∀ i ∈ S, L i = n → d i = a)
    (hex : a ≠ 0 → ∃ i ∈ S, L i = n) :
    ShowsDigit b (scale b n * series b S L d) a := by
  classical
  let P := S.filter fun i => L i < n
  let R := S.filter fun i => ¬ L i < n
  let M := R.filter fun i => L i = n
  let T := R.filter fun i => L i ≠ n
  have memM : ∀ i, i ∈ M ↔ i ∈ S ∧ L i = n := by
    intro i
    simp only [M, R, mem_filter]
    grind
  have memT : ∀ i, i ∈ T ↔ i ∈ S ∧ n < L i := by
    intro i
    simp only [T, R, mem_filter]
    grind
  have split : series b S L d = series b P L d + (series b M L d + series b T L d) := by
    unfold series P M T R
    rw [sum_filter_add_sum_filter_not, sum_filter_add_sum_filter_not]
  obtain ⟨k, hk⟩ := past hb d (n := n) (S := P) (L := L) fun _ hi => (mem_filter.mp hi).2
  have middle : scale b n * series b M L d = a := by
    by_cases hz : a = 0
    · rw [hz]
      unfold series
      rw [sum_eq_zero]
      · simp
      · intro i hi
        obtain ⟨hs, hl⟩ := (memM i).mp hi
        simp [hget i hs hl, hz]
    obtain ⟨i, hi, he⟩ := hex hz
    have hM : M = {i} := by
      ext j
      rw [memM, mem_singleton]
      exact ⟨fun h => hinj h.1 hi (h.2.trans he.symm), by rintro rfl; exact ⟨hi, he⟩⟩
    unfold series
    rw [hM, sum_singleton, hget i hi he, he, mul_left_comm, slot_scale hb le_rfl]
    simp [slot, scale]
  let J := fun i => L i - n
  have hJ : Set.InjOn J T := by
    intro i hi j hj he
    obtain ⟨hiS, hiL⟩ := (memT i).mp hi
    obtain ⟨hjS, hjL⟩ := (memT j).mp hj
    exact hinj hiS hjS (by unfold J at he; omega)
  have future : scale b n * series b T L d = series b T J d := by
    unfold series
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_left_comm, slot_scale hb ((memT i).mp hi).2.le]
  have hr := series_bounds hb hJ (fun i hi => Nat.sub_pos_of_lt ((memT i).mp hi).2)
    (fun i hi => hd i ((memT i).mp hi).1)
  refine ⟨k, _, hr.1, hr.2, ?_⟩
  rw [split, mul_add, mul_add, hk, middle, future, Nat.cast_add, add_assoc]

theorem slot_digit (hb : 2 ≤ b) (n i : ℕ) :
    ShowsDigit b (scale b n * slot b i) (if i = n then 1 else 0) := by
  have h := series_digit hb (S := {i}) (L := id) (d := fun _ => 1)
    (n := n) (a := if i = n then 1 else 0)
    (fun _ _ _ _ e => e) (fun _ _ => hb)
    (by simp) (by simp)
  simpa [series] using h

end Erdos120
