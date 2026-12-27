module

public import Erdos120.Steering

/-! Interpolation modulo b in half-open intervals. The endpoints of
the target intervals can be arbitrary reals, including negative values. -/

@[expose] public section
noncomputable section
namespace Erdos120
open Finset

variable {b : ℕ} {ι : Type*}

theorem scale_pos (hb : 2 ≤ b) (d : ℕ) : 0 < scale b d := by
  have h : 0 < b := by omega
  unfold scale
  positivity

theorem scale_add (b d e : ℕ) : scale b (d + e) = scale b d * scale b e :=
  pow_add _ _ _

theorem scale_mul_slot (hb : 2 ≤ b) {i j : ℕ} (h : i ≤ j) :
    scale b j * slot b i = scale b (j-i) := by
  have h' := scale_pos hb i
  rw [← Nat.sub_add_cancel h, scale_add, Nat.add_sub_cancel]
  unfold slot
  field_simp

theorem scale_lb (hb : 2 ≤ b) {d : ℕ} (hd : 0 < d) :
    (b:ℝ)^2 ≤ scale b d := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  exact le_self_pow₀ (by nlinarith) hd.ne'

theorem scale_lb_two (hb : 2 ≤ b) {d : ℕ} (hd : 2 ≤ d) :
    (b:ℝ)^4 ≤ scale b d := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  rw [show 4 = 2*2 by rfl, pow_mul]
  exact pow_le_pow_right₀ (by nlinarith) hd

def InArc (b : ℕ) (v left width : ℝ) : Prop :=
  ∃ k : ℤ, ∃ r ∈ Set.Ico (0:ℝ) width, v = left + r + b * (k:ℝ)

private theorem translate_arc {v left width : ℝ} (h : InArc b v left width) (k : ℤ) :
    InArc b (v + b * (k:ℝ)) left width := by
  obtain ⟨j, r, hr, hv⟩ := h
  refine ⟨j+k, r, hr, ?_⟩
  rw [hv, Int.cast_add]
  ring

private theorem shift_into {x d r : ℝ} (a : ℝ) (hd : 0 < d) (hr : d ≤ r) :
    ∃ k : ℤ, x + d * k ∈ Set.Ico a (a+r) := by
  let k := ⌈(a-x)/d⌉
  have h₁ := (div_le_iff₀ hd).mp (Int.le_ceil ((a-x)/d))
  have h₂ : (k:ℝ) - 1 < (a-x)/d := by
    exact sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _)
  have h₃ := (lt_div_iff₀ hd).mp h₂
  change a-x ≤ (k:ℝ)*d at h₁
  exact ⟨k, by constructor <;> linarith⟩

/-- Start in any interval long enough to accommodate the earliest slot.
Each subsequent phase winds at least once across its predecessor's arc. -/
theorem interpolate (hb : 2 ≤ b) (S : Finset ι) (L : ι → ℕ)
    (left width : ι → ℝ) (hinj : Set.InjOn L ↑S)
    (hw : ∀ i ∈ S, 0 < width i)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, L i < L j → (b:ℝ) ≤ width i * scale b (L j - L i))
    (a r : ℝ) (hr : 0 < r) (hfirst : ∀ i ∈ S, (b:ℝ) ≤ r * scale b (L i)) :
    ∃ x ∈ Set.Ico a (a+r), ∀ i ∈ S, InArc b (scale b (L i) * x) (left i) (width i) := by
  classical
  induction S using Finset.strongInductionOn generalizing a r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨a, by simp [hr], by simp [h]⟩
    obtain ⟨i, hi, hmin⟩ := S.exists_min_image L h
    have hD := scale_pos hb (L i)
    have lt : ∀ j ∈ S.erase i, L i < L j := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      exact lt_of_le_of_ne (hmin j hj') fun he => hne (hinj hj' hi he.symm)
    have first : ∀ j ∈ S.erase i, (b:ℝ) ≤ width i / scale b (L i) * scale b (L j) := by
      intro j hj
      have hle := (lt j hj).le
      have he : scale b (L j) = scale b (L j - L i) * scale b (L i) := by
        rw [← scale_add, Nat.sub_add_cancel hle]
      rw [he, show ∀ w s : ℝ, w / scale b (L i) * (s * scale b (L i)) = w*s from
        fun w s => by field_simp]
      exact hgap i hi j (mem_of_mem_erase hj) (lt j hj)
    obtain ⟨u, hu, hrest⟩ := ih (S.erase i) (erase_ssubset hi)
      (hinj.mono (erase_subset _ _)) (fun j hj => hw j (mem_of_mem_erase hj))
      (fun j hj k hk => hgap j (mem_of_mem_erase hj) k (mem_of_mem_erase hk))
      (left i / scale b (L i)) (width i / scale b (L i)) (div_pos (hw i hi) hD) first
    have hb' : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    obtain ⟨k, hk⟩ := shift_into (x := u) a (div_pos hb' hD) ((div_le_iff₀ hD).mpr (hfirst i hi))
    refine ⟨_, hk, ?_⟩
    intro j hj
    by_cases eq : j = i
    · subst j
      have hlow := (div_le_iff₀ hD).mp hu.1
      have hup := hu.2
      rw [← add_div] at hup
      have hh := (lt_div_iff₀ hD).mp hup
      refine ⟨k, u * scale b (L i) - left i, ⟨by linarith, by linarith⟩, ?_⟩
      field_simp
      ring
    · have hj' := mem_erase.mpr ⟨eq,hj⟩
      let m : ℤ := ((b:ℤ)^2)^(L j-L i) * k
      have hm : (m:ℝ) = scale b (L j-L i) * k := by simp [m, scale]
      have he : scale b (L j) = scale b (L j-L i) * scale b (L i) := by
        rw [← scale_add, Nat.sub_add_cancel (hmin j hj)]
      have hx := translate_arc (hrest j hj') m
      rw [hm, he] at hx
      rw [he, show ∀ D : ℝ, D * scale b (L i) * (u + b / scale b (L i) * (k:ℝ)) =
        D * scale b (L i) * u + b * (D * (k:ℝ)) from fun D => by field_simp]
      exact hx

theorem read_mod {v r : ℝ} (hv : 0 ≤ v) {d : ℕ} {k : ℤ}
    (he : v = d + r + b * (k:ℝ)) (hr : r ∈ Set.Ico (0:ℝ) 1) :
    ⌊v⌋₊ % b = d % b := by
  have hf : ⌊v⌋ = (d:ℤ) + b*k := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith [hr.1, hr.2]
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, Int.natCast_floor_eq_floor hv, hf,
    Int.add_mul_emod_self_left, Int.natCast_emod]

end Erdos120
