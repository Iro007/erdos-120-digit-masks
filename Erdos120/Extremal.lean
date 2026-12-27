module

public import Erdos120.Upper
public import Mathlib.Algebra.Order.Floor.Semifield

/-! Sharpness. A first digit in a complete triple must be its first
element. Translating at that position lands in one of the two holes and
cannot change any earlier digit, even if unobserved digits take arbitrary values. -/

@[expose] public section
noncomputable section
namespace Erdos120
open Finset
variable {b m : ℕ} {N : ℕ → ℕ}

def firsts (b : ℕ) : Finset (Fin b) :=
  univ.filter fun d => d.val < 3*(b/3) ∧ d.val % 3 = 0

def rest (b : ℕ) : Finset (Fin b) :=
  univ.filter fun d => 3*(b/3) ≤ d.val

@[simp] theorem mem_firsts {d : Fin b} :
    d ∈ firsts b ↔ d.val < 3*(b/3) ∧ d.val % 3 = 0 := by simp [firsts]

@[simp] theorem mem_rest {d : Fin b} : d ∈ rest b ↔ 3*(b/3) ≤ d.val := by simp [rest]

private theorem sep : Disjoint (firsts b) (rest b) := by
  apply disjoint_left.mpr
  exact fun _ h h' => (mem_firsts.mp h).1.not_ge (mem_rest.mp h')

private theorem count_firsts : (firsts b).card = b/3 := by
  rw [← card_range (b/3)]
  refine card_bij (fun d _ => d.val/3) ?_ ?_ ?_
  · intro d hd
    obtain ⟨_,_⟩ := mem_firsts.mp hd
    exact mem_range.mpr (by omega)
  · intro d hd e he h
    have hd' := mem_firsts.mp hd
    have he' := mem_firsts.mp he
    exact Fin.ext (by omega)
  · intro j hj
    have := mem_range.mp hj
    refine ⟨⟨3*j,by omega⟩,mem_firsts.mpr ?_,?_⟩ <;> dsimp <;> omega

private theorem count_rest : (rest b).card = b%3 := by
  rw [← card_range (b%3)]
  refine card_bij (fun d _ => d.val - 3*(b/3)) ?_ ?_ ?_
  · intro d hd
    have := mem_rest.mp hd
    exact mem_range.mpr (by omega)
  · intro d hd e he h
    have hd' := mem_rest.mp hd
    have he' := mem_rest.mp he
    exact Fin.ext (by omega)
  · intro j hj
    have := mem_range.mp hj
    refine ⟨⟨3*(b/3)+j,by omega⟩,mem_rest.mpr ?_,?_⟩ <;> dsimp <;> omega

def extremal (b m : ℕ) : Finset (Word b m) :=
  univ.filter fun x => ∃ k, x k ∈ firsts b ∧ ∀ j < k, x j ∈ rest b

theorem mem_extremal {x : Word b m} :
    x ∈ extremal b m ↔ ∃ k, x k ∈ firsts b ∧ ∀ j < k, x j ∈ rest b := by
  simp only [extremal,mem_filter,mem_univ,true_and]

private theorem cons_extremal (d : Fin b) (x : Word b m) :
    (Fin.cons d x : Word b (m+1)) ∈ extremal b (m+1) ↔
      d ∈ firsts b ∨ d ∈ rest b ∧ x ∈ extremal b m := by
  rw [mem_extremal, mem_extremal]
  constructor
  · rintro ⟨k,hk,hp⟩
    induction k using Fin.cases with
    | zero => exact .inl (by simpa using hk)
    | succ i =>
      exact .inr ⟨by simpa using hp 0 (Fin.succ_pos i), i, by simpa using hk,
        fun j hj => by simpa using hp j.succ (Fin.succ_lt_succ_iff.mpr hj)⟩
  · rintro (hd | ⟨hd,k,hk,hp⟩)
    · exact ⟨0,by simpa using hd,fun j hj => (Fin.not_lt_zero _ hj).elim⟩
    refine ⟨k.succ,by simpa using hk,?_⟩
    intro i
    induction i using Fin.cases with
    | zero => simpa using hd
    | succ j =>
      intro hj
      simpa using hp j (Fin.succ_lt_succ_iff.mp hj)

theorem extremal_size (b m : ℕ) : 3*(extremal b m).card + (b%3)^m = b^m := by
  induction m with
  | zero =>
    have he : extremal b 0 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨k,_⟩ := mem_extremal.mp hx
      exact Fin.elim0 k
    simp [he]
  | succ m ih =>
    have head : ∀ x ∈ extremal b (m+1), x 0 ∈ firsts b ∪ rest b := by
      intro x hx
      have h := (cons_extremal (x 0) (Fin.tail x)).mp (by rwa [Fin.cons_self_tail])
      exact mem_union.mpr (h.imp_right And.left)
    have full : ∀ d ∈ firsts b, branches (extremal b (m+1)) d = univ := by
      intro d hd
      ext x
      simp only [mem_branches,cons_extremal,hd,true_or,mem_univ]
    have recurs : ∀ d ∈ rest b, branches (extremal b (m+1)) d = extremal b m := by
      intro d hd
      have hn : d ∉ firsts b := fun h => disjoint_left.mp sep h hd
      ext x
      simp only [mem_branches,cons_extremal,hd,hn,false_or,true_and]
    rw [card_branches _ _ head, sum_union sep,
      sum_const_nat (m := b^m) (fun d hd => by rw [full d hd]; simp [Word]),
      sum_const_nat (m := (extremal b m).card) (fun d hd => by rw [recurs d hd]),
      count_firsts, count_rest, pow_succ',pow_succ']
    calc
      _ = (3*(b/3))*b^m + b%3*(3*(extremal b m).card + (b%3)^m) := by ring
      _ = _ := by rw [ih, ← add_mul, Nat.div_add_mod]

private theorem earlier_floor (hb : 2 ≤ b) {i j : ℕ} (hij : i < j) {z w : ℝ}
    (h : ⌊scale b j * z⌋₊ / b = ⌊scale b j * w⌋₊ / b) :
    ⌊scale b i * z⌋₊ = ⌊scale b i * w⌋₊ := by
  let D := (b^2)^(j-i)
  have hb₀ : 0 < b := by omega
  have hd : b ∣ D := ((dvd_refl b).pow (by decide : 2 ≠ 0)).pow
    (Nat.sub_pos_of_lt hij).ne'
  have factor (x : ℝ) : ⌊scale b i * x⌋₊ = ⌊scale b j * x⌋₊ / D := by
    rw [← Nat.floor_div_natCast]
    have hD : (D:ℝ) = scale b (j-i) := by simp [D,scale]
    have he : scale b j = scale b i * scale b (j-i) := by
      rw [← scale_add,Nat.add_sub_of_le hij.le]
    rw [hD,he]
    have hs := scale_pos hb (j-i)
    congr 1
    field_simp
  rw [factor z, factor w]
  obtain ⟨u,hu⟩ := hd
  rw [hu, ← Nat.div_div_eq_div_mul, h, Nat.div_div_eq_div_mul]

private theorem shift_floor (hb : 2 ≤ b) (i : ℕ) {z t : ℝ} (hz : 0 ≤ z)
    (ht : t ∈ Set.Ico (1:ℝ) 2) :
    ∃ n : ℕ, (n = 1 ∨ n = 2) ∧
      ⌊scale b i * (z + t * slot b i)⌋₊ = ⌊scale b i * z⌋₊ + n := by
  have hv := mul_nonneg (scale_pos hb i).le hz
  rw [mul_add,mul_left_comm (scale b i) t,scale_mul_slot hb le_rfl,
    Nat.sub_self,show scale b 0 = 1 by simp [scale],mul_one]
  have lo := Nat.floor_mono (add_le_add_right ht.1 (scale b i*z))
  rw [Nat.floor_add_one hv] at lo
  have hi := Nat.floor_mono (show scale b i*z + t ≤ scale b i*z + 1 + 1 by linarith [ht.2])
  rw [Nat.floor_add_one (by linarith : 0 ≤ scale b i*z + 1),Nat.floor_add_one hv] at hi
  exact ⟨⌊scale b i*z+t⌋₊ - ⌊scale b i*z⌋₊,by omega,by omega⟩

/-- This avoidance construction only needs strict increase of the levels. -/
theorem extremal_avoids (hb : 2 ≤ b) (hn : StrictMono N) (m : ℕ) :
    ¬HasCopy N (extremal b m) := by
  rintro ⟨z,⟨hz,x,hx,hzx⟩,t,ht,h⟩
  obtain ⟨k,hk,hpre⟩ := mem_extremal.mp hx
  obtain ⟨_,y,hy,hwy⟩ := h k
  obtain ⟨n,hn',he⟩ := shift_floor hb (N k) hz.1 ht
  have hk' := mem_firsts.mp hk
  have h₀ := hzx k
  have h₁ := hwy k
  have small : (x k).val + n < b := by omega
  rw [he,← Nat.mod_add_mod,h₀,Nat.mod_eq_of_lt small] at h₁
  have div : ⌊scale b (N k) * z⌋₊ / b =
      ⌊scale b (N k) * (z + t * slot b (N k))⌋₊ / b := by
    let a := ⌊scale b (N k) * z⌋₊
    have eq : a + n = ((x k).val + n) + b * (a / b) := by
      rw [← h₀]
      change a + n = a % b + n + b * (a / b)
      rw [add_right_comm, Nat.mod_add_div]
    rw [he,eq,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt small,zero_add]
  obtain ⟨j,hj,hp⟩ := mem_extremal.mp hy
  rcases lt_trichotomy j k with hjk | hjk | hjk
  · have hxy : x j = y j := by
      apply Fin.ext
      rw [← hzx j,← hwy j,earlier_floor hb (hn (show j.val < k.val from hjk)) div]
    exact disjoint_left.mp sep hj (hxy ▸ hpre j hjk)
  · subst j
    have := mem_firsts.mp hj
    omega
  · have := mem_rest.mp (hp k hjk)
    omega

theorem sharp_threshold (hb : 2 ≤ b) (hN : Ruler N) (m : ℕ) :
    (∀ A : Finset (Word b m), b^m < 3*A.card + (b%3)^m → HasCopy N A) ∧
    (∃ A : Finset (Word b m), 3*A.card + (b%3)^m = b^m ∧ ¬HasCopy N A) :=
  ⟨fun A h => by_contra fun hn => h.not_ge (avoiding_bound hb hN A hn),
    extremal b m, extremal_size b m, extremal_avoids hb hN.mono m⟩

end Erdos120
