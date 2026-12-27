module

public import Erdos120
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Comprobación externa del enunciado para el candidato de Erdős #120.
Ejecutar con `lake env lean Revision120.lean` tras compilar el candidato. -/

@[expose] public section
noncomputable section
open Erdos120 Filter Topology
namespace Revision120

variable {b m : ℕ} {N : ℕ → ℕ}

def a (b : ℕ) (N : ℕ → ℕ) (i : ℕ) : ℝ :=
  (b : ℝ) ^ (-((2 * N i : ℕ) : ℤ))

def M (N : ℕ → ℕ) (A : Set (Fin m → Fin b)) : Set ℝ :=
  {z | z ∈ Set.Icc (0:ℝ) 1 ∧ ∃ x ∈ A, ∀ k : Fin m,
    ⌊z / a b N k⌋ % (b:ℤ) = ((x k).val : ℤ)}

def copy (N : ℕ → ℕ) (A : Set (Fin m → Fin b)) : Prop :=
  ∃ z ∈ M N A, ∃ t ∈ Set.Ico (1:ℝ) 2, ∀ i : ℕ, z + t * a b N i ∈ M N A

theorem a_eq (b : ℕ) (N : ℕ → ℕ) (i : ℕ) : a b N i = slot b (N i) := by
  rw [a, zpow_neg, zpow_natCast, pow_mul, slot, scale, one_div]

theorem M_eq (hb : 2 ≤ b) (N : ℕ → ℕ) (A : Finset (Fin m → Fin b)) :
    M N (A : Set (Fin m → Fin b)) = mask N A := by
  ext z
  apply and_congr_right
  intro hz
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun k => ?_
  have hscale : z / a b N k = scale b (N k) * z := by
    rw [a_eq, slot, one_div, div_inv_eq_mul, mul_comm]
  rw [hscale, ← Int.natCast_floor_eq_floor (mul_nonneg (scale_pos hb _).le hz.1),
    ← Int.natCast_emod, Int.natCast_inj]

theorem copy_iff (hb : 2 ≤ b) (N : ℕ → ℕ) (A : Finset (Fin m → Fin b)) :
    copy N (A : Set (Fin m → Fin b)) ↔ HasCopy N A := by
  simp only [copy, HasCopy, M_eq hb, a_eq]

theorem maximum_exact (hb : 2 ≤ b) (hpos : ∀ i, 0 < N i) (hmono : StrictMono N)
    (hdiff : ∀ i j k l, i < j → k < l → N j - N i = N l - N k → i = k ∧ j = l)
    (m : ℕ) :
    IsGreatest {n : ℕ | ∃ A : Set (Fin m → Fin b), ¬ copy N A ∧ n = A.ncard}
      ((b^m - (b % 3)^m) / 3) := by
  have hN : Ruler N := ⟨hpos, hmono, fun {i j k l} => hdiff i j k l⟩
  obtain ⟨hupper, A, heq, ha⟩ := sharp_threshold hb hN m
  constructor
  · refine ⟨A, mt (copy_iff hb N A).mp ha, ?_⟩
    rw [Set.ncard_coe_finset]
    omega
  · rintro n ⟨B, hB, rfl⟩
    let C := B.toFinite.toFinset
    have hC : (C : Set (Fin m → Fin b)) = B := Set.Finite.coe_toFinset _
    rw [← hC, Set.ncard_coe_finset]
    by_contra! h
    apply hB
    rw [← hC, copy_iff hb]
    exact hupper C (by omega)

/- El centro viene forzado por las traslaciones positivas de la sucesión completa. -/
theorem center_forced (hb : 2 ≤ b) (hmono : StrictMono N)
    (A : Finset (Fin m → Fin b)) {z t : ℝ} (ht : 0 ≤ t)
    (hall : ∀ i : ℕ, z + t * slot b (N i) ∈ mask N A) : z ∈ mask N A := by
  have hbase : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hpow : Tendsto (fun i : ℕ => slot b (N i)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ ((b : ℝ)^2)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ (by nlinarith : 1 < (b:ℝ)^2))
    simpa [Function.comp_def, slot, scale, one_div, inv_pow] using h.comp hmono.tendsto_atTop
  have hlim : Tendsto (fun i : ℕ => z + t * slot b (N i)) atTop (𝓝 z) := by
    simpa using (hpow.const_mul t).const_add z
  have hz : z ∈ Set.Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun i => (hall i).1)
  have hfloor : ∀ᶠ i in atTop, ∀ k : Fin m,
      ⌊scale b (N k) * (z + t * slot b (N i))⌋₊ = ⌊scale b (N k) * z⌋₊ := by
    rw [eventually_all]
    intro k
    have hscale := (scale_pos hb (N k)).le
    filter_upwards [(hlim.const_mul (scale b (N k))).eventually
      (gt_mem_nhds (Nat.lt_floor_add_one (scale b (N k) * z)))] with i hi
    have hle : scale b (N k) * z ≤ scale b (N k) * (z + t * slot b (N i)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg ht (slot_pos hb _).le)) hscale
    have hlo := mul_nonneg hscale hz.1
    exact (Nat.floor_eq_iff (hlo.trans hle)).mpr ⟨(Nat.floor_le hlo).trans hle, hi⟩
  obtain ⟨i, hi⟩ := hfloor.exists
  obtain ⟨_, x, hx, hd⟩ := hall i
  exact ⟨hz, x, hx, fun k => by rw [← hi k, hd k]⟩

/- Same maximum when the center need not be listed among the points of the copy. -/
theorem maximum_without_center (hb : 2 ≤ b) (hpos : ∀ i, 0 < N i) (hmono : StrictMono N)
    (hdiff : ∀ i j k l, i < j → k < l → N j - N i = N l - N k → i = k ∧ j = l)
    (m : ℕ) :
    IsGreatest {n : ℕ | ∃ A : Set (Fin m → Fin b),
      ¬ (∃ z : ℝ, ∃ t ∈ Set.Ico (1:ℝ) 2, ∀ i : ℕ, z + t * a b N i ∈ M N A) ∧
      n = A.ncard} ((b^m - (b % 3)^m) / 3) := by
  have heq : ∀ A : Set (Fin m → Fin b), copy N A ↔
      ∃ z : ℝ, ∃ t ∈ Set.Ico (1:ℝ) 2, ∀ i : ℕ, z + t * a b N i ∈ M N A := by
    intro A
    constructor
    · rintro ⟨z, _, h⟩
      exact ⟨z, h⟩
    rintro ⟨z, t, ht, h⟩
    refine ⟨z, ?_, t, ht, h⟩
    let B := A.toFinite.toFinset
    have hB : (B : Set (Fin m → Fin b)) = A := Set.Finite.coe_toFinset _
    rw [← hB, M_eq hb]
    simp only [← hB, M_eq hb, a_eq] at h
    exact center_forced hb hmono B (le_trans zero_le_one ht.1) h
  simpa only [heq] using maximum_exact hb hpos hmono hdiff m

#print axioms maximum_exact
#print axioms center_forced
#print axioms maximum_without_center
end Revision120
