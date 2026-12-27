module

public import Erdos120

/-! Pruebas adversariales independientes para las posibles generalizaciones
del enunciado del candidato. Usar `lake env lean Contrastes120.lean`. -/
@[expose] public section
open Erdos120
noncomputable section
namespace Contrastes120

variable {b m : ℕ} {N : ℕ → ℕ}

/-- Toda máscara no vacía admite la sucesión completa a escalas positivas pequeñas. -/
theorem small_scales (hb : 2 ≤ b) (hN : Ruler N)
    (A : Finset (Word b m)) (hA : A.Nonempty) :
    ∃ z ∈ mask N A, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ico (0:ℝ) δ, ∀ i : ℕ,
      z + t * slot b (N i) ∈ mask N A := by
  obtain ⟨x, hx⟩ := hA
  have hc : 0 ≤ center N x ∧ center N x < 1/3 :=
    series_bounds hb (fun _ _ _ _ he => Fin.ext (hN.mono.injective he))
      (fun k _ => hN.pos k) (fun k _ => (x k).isLt)
  have small (i : ℕ) : slot b (N i) ≤ 1 := by
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    exact (slot_le_sq hb (hN.pos i)).trans (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ) < 1) (by nlinarith) |>.trans (by norm_num))
  refine ⟨center N x, ⟨⟨hc.1, by linarith [hc.2]⟩, x, hx, fun k =>
      (center_digit hb hN x k).read.trans (Nat.mod_eq_of_lt (x k).isLt)⟩,
      slot b (N m) / 2, half_pos (slot_pos hb _), ?_⟩
  intro t ht i
  have hpos := mul_nonneg ht.1 (slot_pos hb (N i)).le
  have hup := (mul_le_of_le_one_right ht.1 (small i)).trans ht.2.le
  refine ⟨⟨add_nonneg hc.1 hpos, by linarith [hc.2,small m]⟩,x,hx,?_⟩
  intro k
  obtain ⟨j,f,hf,hf',he⟩ := center_digit hb hN x k
  have hs := (scale_pos hb (N k)).le
  have hdelta := mul_le_mul_of_nonneg_left hup hs
  rw [← mul_div_assoc, slot_scale hb (hN.mono k.isLt).le] at hdelta
  have hgap := slot_le_sq hb (Nat.sub_pos_of_lt (hN.mono k.isLt))
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hfrac : 1/(b:ℝ)^2 ≤ 1 := by
    rw [div_le_iff₀ (by nlinarith : 0 < (b:ℝ)^2)]
    nlinarith
  rw [mul_add, he]
  have heq : ⌊(↑(b*j+(x k).val):ℝ) + f + scale b (N k) * (t * slot b (N i))⌋₊ =
      b*j+(x k).val :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith [mul_nonneg hs hpos], by linarith⟩
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (x k).isLt]

open Erdos120.Collision in
/-- La obstrucción del centro 000 coexiste con una copia en otro centro. -/
theorem collision_has_copy : HasCopy (fun n => n+1) allowed := by
  have hnear (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/4096 ∨ s = 1/64) :
      195/4096 + s ∈ mask (fun n => n+1) allowed := by
    let z := 195/4096 + s
    have hz : 0 ≤ z := by unfold z; positivity
    have hp : ⌊64*z⌋₊ = 3 ∨ ⌊64*z⌋₊ = 4 := by
      rcases hs' with he | he
      · left
        apply (Nat.floor_eq_iff (by positivity)).mpr
        unfold z
        constructor <;> norm_num <;> linarith
      · right
        apply (Nat.floor_eq_iff (by positivity)).mpr
        unfold z
        constructor <;> norm_num <;> linarith
    have hq : ⌊4096*z⌋₊ = 195 ∨ ⌊4096*z⌋₊ = 196 ∨ ⌊4096*z⌋₊ = 259 := by
      rcases hs' with he | he
      · by_cases ht : s < 1/4096
        · left
          apply (Nat.floor_eq_iff (by positivity)).mpr
          unfold z
          constructor <;> norm_num <;> linarith
        · right; left
          apply (Nat.floor_eq_iff (by positivity)).mpr
          unfold z
          constructor <;> norm_num <;> linarith
      · right; right
        apply (Nat.floor_eq_iff (by positivity)).mpr
        unfold z
        constructor <;> norm_num <;> linarith
    let x : Word 8 3 := fun k =>
      ⟨⌊scale 8 (k.val+1) * z⌋₊ % 8, Nat.mod_lt _ (by decide)⟩
    refine ⟨⟨hz, by rcases hs' with h | h <;> linarith⟩, x, mem_allowed.mpr ?_, fun _ => rfl⟩
    norm_num [x,scale,rule]
    omega
  refine ⟨195/4096, by simpa using hnear 0 le_rfl (.inl (by norm_num)),
    1, ⟨le_rfl, by norm_num⟩, ?_⟩
  intro i
  rw [one_mul]
  apply hnear _ (slot_pos (by decide) _).le
  cases i with
  | zero => right; norm_num [slot, scale]
  | succ i =>
    left
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (4096:ℝ) ≤ (8:ℝ)^4).trans
        (scale_lb_two (b := 8) (d := i+1+1) (by decide) (by omega)))

private theorem digit_relation {z : ℝ} :
    ⌊4*z⌋₊ = ⌊16*z⌋₊ / 4 := by
  rw [← Nat.floor_div_natCast]
  norm_num
  congr 1
  ring

/-- En base dos, pedir las filas 01 y 00 desde el centro 00 es imposible
    aunque ambas admiten el salto diagonal +2. -/
theorem binary_prescription_fails {z t : ℝ} (hz : 0 ≤ z) (ht : t ∈ Set.Ico (1:ℝ) 2)
    (hx : Displays (fun n => 2^n) (![0,0] : Word 2 2) z)
    (hy : Displays (fun n => 2^n) (![0,1] : Word 2 2) (z+t*slot 2 1))
    (hw : Displays (fun n => 2^n) (![0,0] : Word 2 2) (z+t*slot 2 2)) : False := by
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hy₀ := hy 0
  have hy₁ := hy 1
  have hw₀ := hw 0
  have hw₁ := hw 1
  norm_num [scale] at hx₀ hx₁ hy₀ hy₁ hw₀ hw₁
  rw [digit_relation] at hx₀ hy₀ hw₀
  have hfloor (u : ℝ) (hu : 0 ≤ u) (n : ℕ) (hn : 0 < n) (eq : 16*u = 16*z+n*t) :
      ⌊16*z⌋₊ + n ≤ ⌊16*u⌋₊ ∧ ⌊16*u⌋₊ ≤ ⌊16*z⌋₊ + 2*n := by
    have h1 := mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg (α := ℝ) n)
    have h2 := mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg (α := ℝ) n)
    constructor
    · apply Nat.le_floor
      push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ 16*z)]
    · have hi : (⌊16*u⌋₊ : ℝ) < ⌊16*z⌋₊ + 2*(n:ℝ) + 1 := by
        linarith [Nat.floor_le (by positivity : 0 ≤ 16*u), Nat.lt_floor_add_one (16*z)]
      have hi' : ⌊16*u⌋₊ < ⌊16*z⌋₊ + 2*n + 1 := by exact_mod_cast hi
      omega
  have ht' : 0 ≤ t := by linarith [ht.1]
  have hu := hfloor (z+t*slot 2 1) (by unfold slot scale; positivity) 4 (by decide)
    (by norm_num [slot,scale]; ring)
  have hv := hfloor (z+t*slot 2 2) (by unfold slot scale; positivity) 1 (by decide)
    (by norm_num [slot,scale]; ring)
  omega

open Erdos120.NormalizedCounterexample in
/-- En E sí cabe el patrón a escala 1/2. -/
theorem compact_example_small_copy (i : ℕ) :
    (1/2:ℝ) * slot 2 (2^i) ∈ E := by
  have h := slot_le_sq (b := 2) (by decide) (by positivity : 0 < 2^i)
  exact .inl (.inl ⟨by linarith [slot_pos (by decide : 2 ≤ 2) (2^i)], by linarith⟩)

open Erdos120.NormalizedCounterexample in
/-- El desplazamiento crítico 1/256 permite los tres primeros puntos, en la frontera. -/
theorem first_three_fit :
    (-1/256:ℝ) + 1/4 ∈ E ∧ (-1/256:ℝ) + 1/16 ∈ E ∧ (-1/256:ℝ) + 1/256 ∈ E := by
  norm_num [E,Set.mem_Icc]

/-- Si se permite el nivel cero, A = {1} tiene tamaño uno y evita incluso
    las copias sin exigir pertenencia del centro. Se conservan las diferencias. -/
theorem zero_level_fails :
    let L : ℕ → ℕ := fun i => 2^i - 1
    let A : Finset (Word 2 1) := {![1]}
    L 0 = 0 ∧ StrictMono L ∧
    (∀ i j k l, i < j → k < l → L j - L i = L l - L k → i = k ∧ j = l) ∧
    A.card = 1 ∧
    ¬ ∃ z : ℝ, ∃ t ∈ Set.Ico (1:ℝ) 2, ∀ i : ℕ, z + t * slot 2 (L i) ∈ mask L A := by
  intro L A
  refine ⟨by decide, ?_, ?_, Finset.card_singleton _, ?_⟩
  · intro i j hij
    have h : (2:ℕ)^i < 2^j := powers_two.mono hij
    have hp : 0 < (2:ℕ)^i := powers_two.pos i
    dsimp [L]
    omega
  · intro i j k l hij hkl h
    apply powers_two.diff hij hkl
    have hi : 0 < (2:ℕ)^i := powers_two.pos i
    have hk : 0 < (2:ℕ)^k := powers_two.pos k
    dsimp [L] at *
    omega
  · have only_one {u : ℝ} (hu : u ∈ mask L A) : u = 1 := by
      obtain ⟨⟨hu,hu'⟩,x,hx,hd⟩ := hu
      have hx' : x = (![1] : Word 2 1) := Finset.mem_singleton.mp hx
      subst x
      have h := hd 0
      norm_num [scale,L] at h
      by_contra hne
      rw [Nat.floor_eq_zero.mpr (lt_of_le_of_ne hu' hne)] at h
      norm_num at h
    rintro ⟨z,t,ht,h⟩
    have h₀ := only_one (h 0)
    have h₁ := only_one (h 1)
    norm_num [slot,scale,L] at h₀ h₁
    linarith [ht.1]

/-- El centro forzado por aproximación desde la derecha puede perderse
    al tomar un multiplicador negativo y llegar desde la izquierda. -/
theorem negative_direction :
    let N : ℕ → ℕ := fun i => 2^i
    let A : Finset (Word 2 1) := {![0]}
    (1/4:ℝ) ∉ mask N A ∧ ∀ i, 1/4 + (-1:ℝ)*slot 2 (N i) ∈ mask N A := by
  intro N A
  constructor
  · rintro ⟨_,x,hx,hd⟩
    have hx' : x = (![0] : Word 2 1) := Finset.mem_singleton.mp hx
    subst x
    have h := hd 0
    norm_num [scale,N] at h
  intro i
  have hp := slot_pos (by decide : 2 ≤ 2) (N i)
  have hle := slot_le_sq (by decide : 2 ≤ 2) (powers_two.pos i)
  change slot 2 (N i) ≤ 1/(2:ℝ)^2 at hle
  refine ⟨⟨by linarith, by linarith⟩, ![0], Finset.mem_singleton_self _, ?_⟩
  intro k
  fin_cases k
  rw [Nat.floor_eq_zero.mpr]
  · rfl
  · norm_num [scale,N] at *
    linarith

#print axioms zero_level_fails
#print axioms negative_direction
#print axioms small_scales
#print axioms collision_has_copy
#print axioms binary_prescription_fails
#print axioms compact_example_small_copy
#print axioms first_three_fit
end Contrastes120
