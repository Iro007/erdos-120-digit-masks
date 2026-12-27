module

public import Erdos120.Mixed
public import Mathlib.Data.Fintype.BigOperators

/-! The two available increments create disjoint triples of first digits.
The deficit in the packing is inherited recursively by the suffixes. -/

@[expose] public section
namespace Erdos120
open Finset
variable {b m : ℕ}

def branches (A : Finset (Word b (m+1))) (d : Fin b) : Finset (Word b m) :=
  univ.filter fun x => (Fin.cons d x : Word b (m+1)) ∈ A

@[simp] theorem mem_branches {A : Finset (Word b (m+1))} {d : Fin b} {x : Word b m} :
    x ∈ branches A d ↔ (Fin.cons d x : Word b (m+1)) ∈ A := by
  simp [branches]

theorem card_branches (A : Finset (Word b (m+1))) (D : Finset (Fin b))
    (hD : ∀ x ∈ A, x 0 ∈ D) :
    A.card = ∑ d ∈ D, (branches A d).card := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x 0) (t := D) (fun x hx => hD x hx)]
  refine sum_congr rfl fun d _ => ?_
  symm
  refine card_bij (fun y _ => (Fin.cons d y : Word b (m+1))) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_branches.mp hy,Fin.cons_zero ..⟩
  · intro x _ y _ he
    funext k
    simpa using congrFun he k.succ
  · intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    subst d
    exact ⟨Fin.tail x, mem_branches.mpr (by rwa [Fin.cons_self_tail]), Fin.cons_self_tail _⟩

def Moves (A : Finset (Word b m)) : Prop :=
  ∃ x ∈ A, ∀ i, ∃ y ∈ A, CanStep x y i

variable [NeZero b]

private theorem lift_move (hb : 3 ≤ b) (A : Finset (Word b (m+1))) (d : Fin b)
    (hs : (branches A (d+1)).Nonempty ∨ (branches A (d+1+1)).Nonempty)
    (hm : Moves (branches A d)) : Moves A := by
  obtain ⟨x,hx,hy⟩ := hm
  refine ⟨Fin.cons d x, mem_branches.mp hx, ?_⟩
  intro i
  induction i using Fin.cases with
  | zero =>
    have hone : (1 : Fin b).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rcases hs with ⟨z,hz⟩ | ⟨z,hz⟩
    · refine ⟨_, mem_branches.mp hz, fun k hk => (Fin.not_lt_zero k hk).elim, 1, .inl rfl, ?_⟩
      simp only [Fin.cons_zero, Fin.val_add, hone]
    · refine ⟨_, mem_branches.mp hz, fun k hk => (Fin.not_lt_zero k hk).elim, 2, .inr rfl, ?_⟩
      simp only [Fin.cons_zero, Fin.val_add, hone, Nat.mod_add_mod]
  | succ i =>
    obtain ⟨y,hy',hpre,hstep⟩ := hy i
    refine ⟨_, mem_branches.mp hy', ?_, by simpa using hstep⟩
    intro k
    induction k using Fin.cases with
    | zero => simp
    | succ k =>
      intro hk
      simpa using hpre k (Fin.succ_lt_succ_iff.mp hk)

/-- For each child without either successor, two empty children are needed.
The two sets of empty children are disjoint, including across the wrap. -/
private theorem holes (D T : Finset (Fin b))
    (hT : T ⊆ D) (hh : ∀ d ∈ T, d+1 ∉ D ∧ d+1+1 ∉ D) :
    D.card + 2*T.card ≤ b := by
  let U := T.image (fun d => d+1)
  let V := T.image (fun d => d+1+1)
  have hU : U.card = T.card := card_image_iff.mpr fun _ _ _ _ e => add_right_cancel e
  have hV : V.card = T.card :=
    card_image_iff.mpr fun _ _ _ _ e => add_right_cancel (add_right_cancel e)
  have h₁ : Disjoint D (U ∪ V) := by
    apply disjoint_left.mpr
    intro i hi he
    rcases mem_union.mp he with h | h
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact (hh d hd).1 hi
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp h
      exact (hh d hd).2 hi
  have h₂ : Disjoint U V := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    obtain ⟨e,he,heq⟩ := mem_image.mp hj
    exact (hh e he).1 ((add_right_cancel heq).symm ▸ hT hd)
  have h := card_le_univ (D ∪ (U ∪ V))
  rw [card_union_of_disjoint h₁, card_union_of_disjoint h₂, Fintype.card_fin, hU,hV] at h
  omega

omit [NeZero b] in
private theorem node_bound {s u n : ℕ} (h : s + 3*u ≤ b)
    (h₁ : 3*n + s*(b%3)^m ≤ (s+3*u)*b^m) :
    3*n + (b%3)^(m+1) ≤ b^(m+1) := by
  have hu : b%3 + 3*u ≤ b := by omega
  have h₂ := Nat.mul_le_mul_right ((b%3)^m) hu
  have hp := Nat.pow_le_pow_left (Nat.mod_le b 3) m
  have h₃ := Nat.mul_le_mul_left (b - (s+3*u)) hp
  rw [Nat.sub_mul,Nat.sub_mul] at h₃
  have h₄ := Nat.mul_le_mul_right ((b%3)^m) h
  have h₅ := Nat.mul_le_mul_right (b^m) h
  rw [pow_succ',pow_succ']
  rw [add_mul] at h₂ h₄
  rw [add_mul] at h₃
  omega

theorem tree_bound (hb : 3 ≤ b) (A : Finset (Word b m)) (ha : ¬ Moves A) :
    3*A.card + (b%3)^m ≤ b^m := by
  classical
  induction m with
  | zero =>
    have h : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      ha ⟨x,hx,fun i => Fin.elim0 i⟩
    simp [h]
  | succ m ih =>
    let D := univ.filter fun d => (branches A d).Nonempty
    let T := D.filter fun d => d+1 ∉ D ∧ d+1+1 ∉ D
    let S := D \ T
    have hD : ∀ x ∈ A, x 0 ∈ D := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, Fin.tail x, mem_branches.mpr ?_⟩
      rwa [Fin.cons_self_tail]
    have hT : T ⊆ D := filter_subset _ _
    have hS : S.card + T.card = D.card := card_sdiff_add_card_eq_card hT
    have hholes := holes D T hT (fun _ h => (mem_filter.mp h).2)
    have hs : ∀ d ∈ S, ¬ Moves (branches A d) := by
      intro d hd hm
      obtain ⟨hd₁,hd₂⟩ := mem_sdiff.mp hd
      apply ha
      refine lift_move hb A d ?_ hm
      by_contra! hn
      exact hd₂ (mem_filter.mpr ⟨hd₁, by simpa [D] using hn⟩)
    have bs : 3*(∑ d ∈ S, (branches A d).card) + S.card*(b%3)^m ≤ S.card*b^m := by
      have h := sum_le_sum (s := S) (fun d hd => ih (branches A d) (hs d hd))
      simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] using h
    have bt : (∑ d ∈ T, (branches A d).card) ≤ T.card*b^m := by
      have h := sum_le_sum (s := T) (fun d _ => card_le_univ (branches A d))
      simpa [Word, Fintype.card_pi_const] using h
    have total : A.card = (∑ d ∈ S, (branches A d).card) +
        ∑ d ∈ T, (branches A d).card := by
      rw [card_branches A D hD]
      exact (sum_sdiff hT).symm
    apply node_bound (s := S.card) (u := T.card) (by omega)
    rw [total, add_mul, mul_assoc]
    omega

end Erdos120
