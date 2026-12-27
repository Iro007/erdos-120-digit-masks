module

public import Erdos120.Digits
public import Erdos120.Prefix
public import Mathlib.Data.Fintype.Prod

/-! For a sequence of slots with distinct positive differences, each
off-diagonal digit of a later slot can be prescribed independently, using
one real multiplier for the entire sequence. -/

@[expose] public section
noncomputable section
namespace Erdos120

open Finset

structure Ruler (N : ℕ → ℕ) : Prop where
  pos : ∀ j, 0 < N j
  mono : StrictMono N
  diff : ∀ {i j k l}, i < j → k < l → N j - N i = N l - N k → i = k ∧ j = l

theorem powers_two : Ruler (fun n => 2^n) := by
  have mono : StrictMono (fun n : ℕ => (2:ℕ)^n) := fun _ _ h =>
    Nat.pow_lt_pow_right (by decide) h
  have sep : ∀ {i j k l : ℕ}, j < l → k < l → 2^j - 2^i < (2:ℕ)^l - 2^k := by
    intro i j k l hj hk
    have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hj)
    have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_of_lt hk)
    rw [pow_succ] at h₁ h₂
    have hi : 0 < (2:ℕ)^i := by positivity
    have hk' : 0 < (2:ℕ)^k := by positivity
    omega
  refine ⟨fun _ => by positivity, mono, ?_⟩
  intro i j k l hij hkl h
  rcases lt_trichotomy j l with hlt | heq | hgt
  · exact ((sep (i := i) hlt hkl).ne h).elim
  · subst l
    have hi : 2^i < (2:ℕ)^j := mono hij
    have hk : 2^k < (2:ℕ)^j := mono hkl
    exact ⟨mono.injective (by omega), rfl⟩
  · exact ((sep (i := k) hgt hij).ne h.symm).elim

variable {b m : ℕ} {N : ℕ → ℕ}

def Displays (N : ℕ → ℕ) (x : Word b m) (z : ℝ) : Prop :=
  ∀ k : Fin m, ⌊scale b (N k) * z⌋₊ % b = (x k).val

def mask (N : ℕ → ℕ) (A : Finset (Word b m)) : Set ℝ :=
  {z | z ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ x ∈ A, Displays N x z}

def pairs (m : ℕ) :=
  (univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2

def dist (N : ℕ → ℕ) (p : Fin m × Fin m) := N p.2 - N p.1

theorem dist_inj (hN : Ruler N) : Set.InjOn (dist (m := m) N) ↑(pairs m) := by
  intro p hp q hq he
  obtain ⟨h₁, h₂⟩ := hN.diff (show p.1.val < p.2.val from (mem_filter.mp hp).2)
    (show q.1.val < q.2.val from (mem_filter.mp hq).2) he
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

theorem dist_pos (hN : Ruler N) (p : Fin m × Fin m) (hp : p ∈ pairs m) :
    0 < dist N p :=
  Nat.sub_pos_of_lt (hN.mono (show p.1.val < p.2.val from (mem_filter.mp hp).2))

def center (N : ℕ → ℕ) (x : Word b m) :=
  series b univ (fun k => N k.val) (fun k : Fin m => (x k).val)

theorem center_digit (hb : 2 ≤ b) (hN : Ruler N) (x : Word b m) (k : Fin m) :
    ShowsDigit b (scale b (N k) * center N x) (x k).val := by
  apply series_digit hb
  · exact fun _ _ _ _ he => Fin.ext (hN.mono.injective he)
  · exact fun i _ => (x i).isLt
  · intro i _ he
    rw [show i = k from Fin.ext (hN.mono.injective he)]
  · exact fun _ => ⟨k, mem_univ _, rfl⟩

private theorem shift_digit (hb : 2 ≤ b) (hN : Ruler N)
    (D : Fin m × Fin m → ℕ) (hD : ∀ p, D p < b)
    (i : ℕ) (k : Fin m) :
    ShowsDigit b
      (scale b (N k) * (series b (pairs m) (dist N) D * slot b (N i)))
      (if h : i < k.val then D (⟨i, h.trans k.isLt⟩, k) else 0) := by
  have shift : series b (pairs m) (dist N) D * slot b (N i) =
      series b (pairs m) (fun p => dist N p + N i) D := by
    unfold series
    rw [sum_mul]
    simp only [slot_add, mul_assoc]
  rw [shift]
  apply series_digit hb
  · exact fun _ hp _ hq he => dist_inj hN hp hq (Nat.add_right_cancel he)
  · exact fun p _ => hD p
  · intro p hp he
    have hd := dist_pos hN p hp
    have hik : i < k.val := hN.mono.lt_iff_lt.mp (by omega)
    simp only [hik, dite_true]
    congr 1
    apply dist_inj hN hp (mem_filter.mpr ⟨mem_univ _, hik⟩)
    change dist N p = N k - N i
    omega
  · intro hn
    split at hn
    next hik =>
      exact ⟨(⟨i, hik.trans k.isLt⟩, k), mem_filter.mpr ⟨mem_univ _, hik⟩,
        Nat.sub_add_cancel (hN.mono hik).le⟩
    next => exact (hn rfl).elim

private theorem slot_small (hb : 2 ≤ b) (hN : Ruler N) (i : ℕ) :
    slot b (N i) < 1/3 := by
  have hu := series_bounds hb (S := {i}) (L := N) (d := fun _ => 1)
    hN.mono.injective.injOn (fun j _ => hN.pos j) (fun _ _ => hb)
  simpa [series] using hu.2

variable [NeZero b]

/-- The row at index i must keep the digits preceding i and increment
digit i. All later tested digits are free, simultaneously for all rows. -/
theorem steer (hb : 2 ≤ b) (hN : Ruler N) (x : Word b m)
    (y : Fin m → Word b m) (hy : ∀ i, ExtendsAt x (y i) i) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1, Displays N x z ∧
      ∃ t ∈ Set.Ico (1 : ℝ) 2, ∀ i : ℕ,
        z + t * slot b (N i) ∈ Set.Icc (0 : ℝ) 1 ∧
        Displays N (if h : i < m then y ⟨i, h⟩ else x) (z + t * slot b (N i)) := by
  let D := fun p : Fin m × Fin m => (y p.1 p.2 - x p.2).val
  have hD : ∀ p, D p < b := fun p => (y p.1 p.2 - x p.2).isLt
  let w := series b (pairs m) (dist N) D
  have hw : 0 ≤ w ∧ w < 1/3 :=
    series_bounds hb (dist_inj hN) (dist_pos hN) fun p _ => hD p
  have hz : 0 ≤ center N x ∧ center N x < 1/3 :=
    series_bounds hb (fun _ _ _ _ he => Fin.ext (hN.mono.injective he))
      (fun k _ => hN.pos k) (fun k _ => (x k).isLt)
  refine ⟨center N x, ⟨hz.1, by linarith⟩, ?_, 1+w, ⟨by linarith, by linarith⟩, ?_⟩
  · intro k
    exact (center_digit hb hN x k).read.trans (Nat.mod_eq_of_lt (x k).isLt)
  intro i
  constructor
  · have hp := slot_pos hb (N i)
    have hu := slot_small hb hN i
    constructor
    · exact add_nonneg hz.1 (mul_nonneg (by linarith) hp.le)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hw.2.le) hp.le]
  intro k
  have hread := (center_digit hb hN x k).sum3 (slot_digit hb (N k) (N i))
    (shift_digit hb hN D hD i k)
  rw [show center N x + (1+w) * slot b (N i) =
    center N x + slot b (N i) + w * slot b (N i) by ring, mul_add, mul_add]
  refine hread.trans ?_
  simp only [hN.mono.injective.eq_iff]
  rcases lt_trichotomy i k.val with hlt | heq | hgt
  · have him := hlt.trans k.isLt
    simp only [hlt.ne, ↓reduceIte, hlt, him, dite_true, add_zero, D]
    rw [← Fin.val_add, add_sub_cancel]
  · subst i
    have h1 : (1 : Fin b).val = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt hb
    simp only [↓reduceIte, lt_self_iff_false, k.isLt, dite_false, dite_true, add_zero, Fin.eta]
    rw [(hy k).2, Fin.val_add, h1]
  · simp only [hgt.ne', ↓reduceIte, hgt.not_gt, dite_false, add_zero, Nat.mod_eq_of_lt (x k).isLt]
    split
    next him => rw [(hy ⟨i, him⟩).1 k hgt]
    next => rfl

/-- A normalized copy of the *entire* sequence lies in any mask accepting
strictly more words than it rejects, at any finite number of tested slots. -/
theorem copy_in_mask (hb : 2 ≤ b) (hN : Ruler N)
    (A : Finset (Word b m)) (hA : Aᶜ.card < A.card) :
    ∃ z ∈ mask N A, ∃ t ∈ Set.Ico (1 : ℝ) 2,
      ∀ i : ℕ, z + t * slot b (N i) ∈ mask N A := by
  obtain ⟨x, hx, hv⟩ := viable_of_majority A hA
  unfold Viable at hv
  choose y hy he using hv
  obtain ⟨z, hz, hd, t, ht, h⟩ := steer hb hN x y he
  refine ⟨z, ⟨hz, x, hx, hd⟩, t, ht, fun i => ⟨(h i).1, _, ?_, (h i).2⟩⟩
  split
  · exact hy _
  · exact hx

end Erdos120
