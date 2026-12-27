module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-! A sharp counting bound for words admitting every incremented prefix. -/

@[expose] public section
namespace Erdos120

open Finset

variable {b m : ℕ} [NeZero b]

abbrev Word (b m : ℕ) := Fin m → Fin b

def ExtendsAt (x y : Word b m) (i : Fin m) : Prop :=
  (∀ k < i, y k = x k) ∧ y i = x i + 1

def Viable (A : Finset (Word b m)) (x : Word b m) : Prop :=
  ∀ i, ∃ y ∈ A, ExtendsAt x y i

private def bump (x : Word b m) (i : Fin m) :=
  Function.update x i (x i + 1)

private theorem bump_self (x : Word b m) (i : Fin m) : ExtendsAt x (bump x i) i :=
  ⟨fun _ h => Function.update_of_ne h.ne _ _, Function.update_self ..⟩

private theorem collision {x y : Word b m} {i j : Fin m}
    (h : bump x i = bump y j) (hij : i < j) : ExtendsAt x y i := by
  have same : ∀ k < j, y k = bump x i k :=
    fun k hk => by rw [h, (bump_self y j).1 k hk]
  exact ⟨fun k hk => (same k (hk.trans hij)).trans ((bump_self x i).1 k hk),
    (same i hij).trans (bump_self x i).2⟩

/-- Send a stalled word to a missing word by incrementing the digit at
one failed index. If two such images agree with different indices, the
original word of the later index supplies a completion at the earlier one. -/
theorem stalled_bound (A B : Finset (Word b m)) (hsub : B ⊆ A)
    (hbad : ∀ x ∈ B, ¬Viable A x) : B.card ≤ Aᶜ.card := by
  classical
  have fail : ∀ x : B, ∃ i, ∀ y ∈ A, ¬ExtendsAt x.val y i := by
    intro x
    simpa [Viable] using hbad x.val x.property
  choose idx hidx using fail
  let f : B → ↥(Aᶜ) := fun x =>
    ⟨bump x.val (idx x), mem_compl.mpr fun h =>
      hidx x _ h (bump_self _ _)⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : bump x.val (idx x) = bump y.val (idx y) := congrArg Subtype.val h
    have hi : idx x = idx y := by
      rcases lt_trichotomy (idx x) (idx y) with hlt | heq | hgt
      · exact (hidx x y.val (hsub y.property) (collision he hlt)).elim
      · exact heq
      · exact (hidx y x.val (hsub x.property) (collision he.symm hgt)).elim
    rw [hi] at he
    apply Subtype.ext
    funext k
    have hk := congrFun he k
    by_cases hj : k = idx y
    · simpa [bump, hj] using hk
    · simpa [bump, hj] using hk
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem viable_of_majority (A : Finset (Word b m)) (h : Aᶜ.card < A.card) :
    ∃ x ∈ A, Viable A x := by
  by_contra! hbad
  exact h.not_ge (stalled_bound A A (by rfl) hbad)

end Erdos120
