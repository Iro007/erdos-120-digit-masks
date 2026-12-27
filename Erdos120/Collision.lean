module

public import Erdos120.Steering
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

/-! Observing slot 3 as well as slots 1 and 2 breaks the implication
from viability of a specified word to realizability at that word. -/

@[expose] public section
noncomputable section
namespace Erdos120.Collision
open Finset

def rule (p q r : ℕ) : Prop :=
  ((p = 1 ∨ p = 2) → q = 0) ∧ ((q = 1 ∨ q = 2) → r = 2)

def allowed : Finset (Word 8 3) := by
  classical
  exact univ.filter fun x => rule (x 0).val (x 1).val (x 2).val

theorem mem_allowed {x : Word 8 3} :
    x ∈ allowed ↔ rule (x 0).val (x 1).val (x 2).val := by
  simp [allowed]

private def free (i : Fin 6) : Fin 8 :=
  ⟨if i.val = 0 then 0 else i.val + 2, by split <;> omega⟩

theorem majority : allowedᶜ.card < allowed.card := by
  have hinj : Function.Injective free := by
    intro u v h
    have h' := congrArg Fin.val h
    simp only [free] at h'
    split_ifs at h' <;> omega
  have skip : ∀ i, ¬ ((free i).val = 1 ∨ (free i).val = 2) := by unfold free; decide
  let f : Fin 6 × Fin 6 × Fin 8 → ↥allowed :=
    fun ⟨u,v,w⟩ => ⟨![free u, free v, w], by
      rw [mem_allowed]
      change rule (free u).val (free v).val w.val
      exact ⟨fun h => (skip u h).elim, fun h => (skip v h).elim⟩⟩
  have hf : Function.Injective f := by
    rintro ⟨u,v,w⟩ ⟨u',v',w'⟩ h
    have h' : (![free u, free v, w] : Word 8 3) = ![free u', free v', w'] :=
      congrArg Subtype.val h
    exact Prod.ext (hinj (congrFun h' 0)) (Prod.ext (hinj (congrFun h' 1)) (congrFun h' 2))
  have lower := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at lower
  rw [card_compl]
  simp only [Word, Fintype.card_fun, Fintype.card_fin]
  omega

def zeroWord : Word 8 3 := ![0,0,0]

theorem zero_viable : zeroWord ∈ allowed ∧ Viable allowed zeroWord := by
  refine ⟨mem_allowed.mpr (by unfold zeroWord rule; decide), ?_⟩
  intro i
  fin_cases i
  · exact ⟨![1,0,0], mem_allowed.mpr (by unfold rule; decide),
      by unfold ExtendsAt zeroWord; decide⟩
  · exact ⟨![0,1,2], mem_allowed.mpr (by unfold rule; decide),
      by unfold ExtendsAt zeroWord; decide⟩
  · exact ⟨![0,0,1], mem_allowed.mpr (by unfold rule; decide),
      by unfold ExtendsAt zeroWord; decide⟩

private theorem carry {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ⌊a⌋₊ % 8 = 0) :
    ⌊a + d⌋₊ % 8 = ⌊d⌋₊ % 8 ∨ ⌊a + d⌋₊ % 8 = (⌊d⌋₊ + 1) % 8 := by
  have hl : ⌊a⌋₊ + ⌊d⌋₊ ≤ ⌊a + d⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact add_le_add (Nat.floor_le ha) (Nat.floor_le hd)
  have hhi : (↑⌊a + d⌋₊ : ℝ) < ↑⌊a⌋₊ + ↑⌊d⌋₊ + 2 := by
    linarith [Nat.floor_le (add_nonneg ha hd), Nat.lt_floor_add_one a, Nat.lt_floor_add_one d]
  have hu : ⌊a + d⌋₊ < ⌊a⌋₊ + ⌊d⌋₊ + 2 := by exact_mod_cast hhi
  omega

def observes (z : ℝ) : Prop :=
  rule (⌊64*z⌋₊ % 8) (⌊4096*z⌋₊ % 8) (⌊262144*z⌋₊ % 8)

theorem mask_test {z : ℝ} (h : z ∈ mask (fun n => n+1) allowed) : observes z := by
  obtain ⟨_, x, hx, h⟩ := h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [scale] at h0 h1 h2
  unfold observes
  rw [h0, h1, h2]
  exact mem_allowed.mp hx

/-- Row 0 at slot 2 and row 1 at slot 3 both see a shift of 64t.
Their forced residues differ by two, even though each carry is at most one. -/
theorem obstructed {z t : ℝ} (hz : 0 ≤ z)
    (hx : Displays (fun n => n+1) zeroWord z) (ht : t ∈ Set.Ico (1:ℝ) 2) :
    ¬ (z + t * slot 8 1 ∈ mask (fun n => n+1) allowed ∧
       z + t * slot 8 2 ∈ mask (fun n => n+1) allowed) := by
  rintro ⟨h, h'⟩
  have r := mask_test h
  have s := mask_test h'
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  norm_num [zeroWord, scale] at h0 h1 h2
  have ht' : 0 ≤ t := by linarith [ht.1]
  have ht1 : ⌊t⌋₊ = 1 := Nat.floor_eq_iff ht' |>.mpr (by norm_num; exact ht)
  have u := carry (show 0 ≤ 64*z by positivity) ht' h0
  have v := carry (show 0 ≤ 4096*z by positivity) ht' h1
  have w := carry (show 0 ≤ 4096*z by positivity) (show 0 ≤ 64*t by positivity) h1
  have y := carry (show 0 ≤ 262144*z by positivity) (show 0 ≤ 64*t by positivity) h2
  have hr := r.1
  have hs := s.2
  rw [show 64*(z+t*slot 8 1) = 64*z+t by norm_num [slot, scale]; ring,
      show 4096*(z+t*slot 8 1) = 4096*z+64*t by norm_num [slot, scale]; ring] at hr
  rw [show 4096*(z+t*slot 8 2) = 4096*z+t by norm_num [slot, scale]; ring,
      show 262144*(z+t*slot 8 2) = 262144*z+64*t by norm_num [slot, scale]; ring] at hs
  have a := hr (by omega)
  have b := hs (by omega)
  omega

end Erdos120.Collision
