module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

/-! A compact majority set excluding normalized copies of the doubly exponential sequence.
The three indices 0, 1 and 3 already suffice. The centre can be any real number.
Tested with Lean and mathlib v4.36.0. -/

@[expose] public section
open Set MeasureTheory

namespace Erdos120.NormalizedCounterexample

noncomputable def E : Set ℝ :=
  Icc 0 (63/256) ∪ Icc (160/256) (167/256) ∪ Icc (192/256) (255/256)

theorem compact_E : IsCompact E :=
  (isCompact_Icc.union isCompact_Icc).union isCompact_Icc

theorem subset_unit : E ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  rcases hx with ((⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | ⟨h₁, h₂⟩) <;>
    constructor <;> linarith

theorem volume_E : volume E = ENNReal.ofReal (133/256) := by
  have h₁ : Disjoint (Icc (0 : ℝ) (63/256)) (Icc (160/256) (167/256)) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨_, hx⟩ ⟨hy, _⟩
    linarith
  have h₂ : Disjoint (Icc (0 : ℝ) (63/256) ∪ Icc (160/256) (167/256))
      (Icc (192/256) (255/256)) := by
    apply Set.disjoint_left.mpr
    rintro x (⟨_, hx⟩ | ⟨_, hx⟩) ⟨hy, _⟩ <;> linarith
  unfold E
  rw [measure_union h₂ measurableSet_Icc, measure_union h₁ measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

theorem three_points (z t : ℝ) (ht : t ∈ Ico (1 : ℝ) 2)
    (h₀ : z + t/4 ∈ E) (h₁ : z + t/16 ∈ E) (h₃ : z + t/65536 ∈ E) : False := by
  obtain ⟨ht₁, ht₂⟩ := ht
  rcases h₃ with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩) <;>
    rcases h₀ with ((⟨hc, hd⟩ | ⟨hc, hd⟩) | ⟨hc, hd⟩) <;>
    rcases h₁ with ((⟨he, hf⟩ | ⟨he, hf⟩) | ⟨he, hf⟩) <;>
    linarith

theorem majority_counterexample :
    ∃ S : Set ℝ, IsCompact S ∧ MeasurableSet S ∧ S ⊆ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (1/2) < volume S ∧
      ∀ z : ℝ, ∀ t ∈ Ico (1 : ℝ) 2, ¬ ∀ i : ℕ,
        z + t * (1 / ((2 : ℝ) ^ (2 * 2^i))) ∈ S := by
  refine ⟨E, compact_E, compact_E.measurableSet, subset_unit, ?_, ?_⟩
  · rw [volume_E]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  · intro z t ht hall
    have h₀ := hall 0
    have h₁ := hall 1
    have h₃ := hall 3
    norm_num [mul_one_div] at h₀ h₁ h₃
    exact three_points z t ht h₀ h₁ h₃

end Erdos120.NormalizedCounterexample
