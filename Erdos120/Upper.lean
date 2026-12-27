module

public import Erdos120.Tree

/-! Upper bound on the number of accepted words in a mask avoiding a
normalized copy. In base two every nonempty mask already has a copy. -/

@[expose] public section
noncomputable section
namespace Erdos120
open Finset

variable {b m : ℕ} {N : ℕ → ℕ}

private theorem quarter {i : ℕ} (hi : 0 < i) : slot 2 i ≤ 1/4 := by
  have h := slot_le_sq (b := 2) (by decide) hi
  norm_num at h
  exact h

theorem binary_copy (hN : Ruler N) (A : Finset (Word 2 m)) (hA : A.Nonempty) :
    HasCopy N A := by
  obtain ⟨x,hx⟩ := hA
  have hb : 2 ≤ 2 := le_rfl
  let c := center N x
  let δ := slot 2 (N m) / 6
  have hc : 0 ≤ c ∧ c < 1/3 :=
    series_bounds hb (fun _ _ _ _ he => Fin.ext (hN.mono.injective he))
      (fun k _ => hN.pos k) (fun k _ => (x k).isLt)
  have hp : 0 < δ := div_pos (slot_pos hb _) (by norm_num)
  have hd : δ ≤ 1/6 := by unfold δ; linarith [quarter (hN.pos m)]
  have hδ (k : Fin m) : scale 2 (N k) * δ ≤ 1/6 := by
    unfold δ
    rw [← mul_div_assoc, slot_scale hb (hN.mono k.isLt).le]
    linarith [quarter (Nat.sub_pos_of_lt (hN.mono k.isLt))]
  have ht : 2-δ ∈ Set.Ico (1:ℝ) 2 := ⟨by linarith, by linarith⟩
  have hz := add_nonneg hc.1 hp.le
  refine ⟨c+δ, ⟨⟨hz,by linarith [hc.2]⟩,x,hx,?_⟩,2-δ,ht,?_⟩
  · intro k
    obtain ⟨j,f,hf,hf',he⟩ := center_digit hb hN x k
    change scale 2 (N k) * c = _ at he
    rw [← Nat.mod_eq_of_lt (x k).isLt]
    refine read_mod (k := j) (r := f + scale 2 (N k) * δ)
      (mul_nonneg (scale_pos hb _).le hz) ?_ ?_
    · rw [mul_add, he]
      push_cast
      ring
    · exact ⟨add_nonneg hf (mul_nonneg (scale_pos hb _).le hp.le), by linarith [hδ k]⟩
  intro i
  have hs := slot_pos hb (N i)
  have hs' := quarter (hN.pos i)
  have hz' := add_nonneg hz (mul_nonneg (show 0 ≤ 2-δ by linarith) hs.le)
  refine ⟨⟨hz',by nlinarith [hc.2]⟩,x,hx,?_⟩
  intro k
  obtain ⟨j,f,hf,hf',he⟩ := center_digit hb hN x k
  change scale 2 (N k) * c = _ at he
  let r := f + (scale 2 (N k) * δ) * (1 - slot 2 (N i))
  have hv := mul_nonneg (scale_pos hb (N k)).le hz'
  have hd' := mul_nonneg (scale_pos hb (N k)).le hp.le
  have hr : r ∈ Set.Ico (0:ℝ) (1/2) := by
    unfold r
    exact ⟨add_nonneg hf (mul_nonneg hd' (by linarith)), by nlinarith [hδ k]⟩
  have eq : scale 2 (N k) * (c + δ + (2-δ)*slot 2 (N i)) =
      (x k).val + r + 2 * (j:ℝ) + 2 * (scale 2 (N k) * slot 2 (N i)) := by
    push_cast at he
    unfold r
    linarith
  rw [← Nat.mod_eq_of_lt (x k).isLt]
  rcases le_or_gt i k.val with hik | hik
  · rw [scale_mul_slot hb (hN.mono.monotone hik)] at eq
    refine read_mod (k := j + ((2:ℤ)^2)^(N k - N i)) (r := r) hv ?_
      ⟨hr.1,by linarith [hr.2]⟩
    rw [eq]
    unfold scale
    push_cast
    ring
  · rw [slot_scale hb (hN.mono hik).le] at eq
    refine read_mod (k := j) (r := r + 2*slot 2 (N i - N k)) hv ?_ ?_
    · rw [eq]
      push_cast
      ring
    · constructor
      · linarith [hr.1, slot_pos hb (N i - N k)]
      · linarith [hr.2, quarter (Nat.sub_pos_of_lt (hN.mono hik))]

theorem avoiding_bound (hb : 2 ≤ b) (hN : Ruler N) (A : Finset (Word b m))
    (ha : ¬HasCopy N A) : 3*A.card + (b%3)^m ≤ b^m := by
  rcases eq_or_lt_of_le hb with h | h
  · subst b
    have he := not_nonempty_iff_eq_empty.mp (fun hn => ha (binary_copy hN A hn))
    simp [he]
  · let : NeZero b := ⟨by omega⟩
    apply tree_bound h A
    rintro ⟨x,hx,hy⟩
    exact ha (mixed_copy h hN A x hx hy)

end Erdos120
