module

public import Erdos120.Interpolation

/-! Realization of both possible diagonal carries with a common multiplier.
There can be at most one pair of slots separated by a single level. -/

@[expose] public section
noncomputable section
namespace Erdos120
open Finset

variable {b m : ℕ} {N : ℕ → ℕ}

def CanStep (x y : Word b m) (i : Fin m) : Prop :=
  (∀ k < i, y k = x k) ∧ ∃ h : ℕ, (h = 1 ∨ h = 2) ∧
    (y i).val = ((x i).val + h) % b

def HasCopy (N : ℕ → ℕ) (A : Finset (Word b m)) : Prop :=
  ∃ z ∈ mask N A, ∃ t ∈ Set.Ico (1 : ℝ) 2, ∀ i : ℕ,
    z + t * slot b (N i) ∈ mask N A

theorem slot_le_sq (hb : 2 ≤ b) {n : ℕ} (hn : 0 < n) :
    slot b n ≤ 1 / (b:ℝ)^2 := by
  have h : 0 < b := by omega
  exact one_div_le_one_div_of_le (by positivity) (scale_lb hb hn)

private theorem slot_ninth (hb : 3 ≤ b) {n : ℕ} (hn : 0 < n) :
    slot b n ≤ 1/9 := by
  have h : (3:ℝ) ≤ b := by exact_mod_cast hb
  exact (slot_le_sq (by omega : 2 ≤ b) hn).trans
    (one_div_le_one_div_of_le (by norm_num) (by nlinarith))

private theorem big_gap (hb : 3 ≤ b) {n : ℕ} (hn : 0 < n) :
    (b:ℝ) ≤ 1/3 * scale b n := by
  have h : (3:ℝ) ≤ b := by exact_mod_cast hb
  nlinarith [scale_lb (by omega : 2 ≤ b) hn]

private theorem bigger_gap (hb : 3 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    (b:ℝ) ≤ 1/9 * scale b n := by
  have h : (3:ℝ) ≤ b := by exact_mod_cast hb
  have h' : (9:ℝ) ≤ (b:ℝ)^2 := by nlinarith
  nlinarith [scale_lb_two (by omega : 2 ≤ b) hn, sq_nonneg ((b:ℝ)^2-1)]

/-- Choose fractional parts in arcs which preserve all earlier slots.
The wider arc is required only at the first index of a unit gap. -/
private theorem phase_windows (hN : Ruler N) (h : Fin m → ℕ)
    (hh : ∀ k, h k = 1 ∨ h k = 2) :
    ∃ a : ℝ, 1 ≤ a ∧ a + 1/3 ≤ 2 ∧
      ∃ l w : Fin m → ℝ, (∀ k, w k = 1/9 ∨ w k = 1/3) ∧
      (∀ i j : Fin m, N i < N j → N j - N i = 1 → w i = 1/3) ∧
      ∀ k, ∀ f ∈ Set.Ico (l k) (l k + w k), f ∈ Set.Ico (0:ℝ) (7/9) ∧
        ∀ t ∈ Set.Ico a (a + 1/3), f+t-h k ∈ Set.Ico (0:ℝ) 1 := by
  by_cases hx : ∃ i j : Fin m, N i < N j ∧ N j - N i = 1 ∧ h i = 2
  · obtain ⟨i, j, hij, hd, hi⟩ := hx
    refine ⟨14/9, by norm_num, by norm_num,
      fun k => if h k = 1 then 0 else 4/9,
      fun k => if h k = 1 then 1/9 else 1/3, ?_, ?_, ?_⟩
    · intro k
      by_cases he : h k = 1 <;> simp [he]
    · intro p q hpq he
      have eq := (hN.diff (hN.mono.lt_iff_lt.mp hpq) (hN.mono.lt_iff_lt.mp hij)
        (he.trans hd.symm)).1
      simp [show p = i from Fin.ext eq, hi]
    · intro k f hf
      rcases hh k with hk | hk <;> simp [hk, Set.mem_Ico] at hf ⊢
      all_goals
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        intro t ht ht'
        constructor <;> linarith
  · refine ⟨4/3, by norm_num, by norm_num,
      fun k => if h k = 1 then 0 else 2/3,
      fun k => if h k = 1 then 1/3 else 1/9, ?_, ?_, ?_⟩
    · intro k
      by_cases he : h k = 1 <;> simp [he]
    · intro p q hpq he
      have hp := (hh p).resolve_right (fun hp => hx ⟨p,q,hpq,he,hp⟩)
      simp [hp]
    · intro k f hf
      rcases hh k with hk | hk <;> simp [hk, Set.mem_Ico] at hf ⊢
      all_goals
        refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        intro t ht ht'
        constructor <;> linarith

private theorem choose_center (hb : 3 ≤ b) (hN : Ruler N) (x : Word b m)
    (h : Fin m → ℕ) (hh : ∀ k, h k = 1 ∨ h k = 2) :
    ∃ z ∈ Set.Ico (0:ℝ) (1/3), ∃ a : ℝ, 1 ≤ a ∧ a + 1/3 ≤ 2 ∧
      ∀ k : Fin m, ∃ j : ℤ, ∃ f ∈ Set.Ico (0:ℝ) (7/9),
        scale b (N k) * z = (x k).val + f + b * (j:ℝ) ∧
        ∀ t ∈ Set.Ico a (a + 1/3), f+t-h k ∈ Set.Ico (0:ℝ) 1 := by
  obtain ⟨a, ha, ha', l, w, hw, hw', hf⟩ := phase_windows hN h hh
  have gap : ∀ i j : Fin m, N i < N j → (b:ℝ) ≤ w i * scale b (N j - N i) := by
    intro i j hij
    rcases hw i with hi | hi
    · rw [hi]
      apply bigger_gap hb
      by_contra! hle
      have he := hw' i j hij (by omega)
      linarith
    · rw [hi]
      exact big_gap hb (Nat.sub_pos_of_lt hij)
  obtain ⟨z,hz,hz'⟩ := interpolate (b := b) (by omega) univ (fun k : Fin m => N k)
    (fun k => (x k).val + l k) w (fun _ _ _ _ he => Fin.ext (hN.mono.injective he))
    (fun i _ => by rcases hw i with hi | hi <;> rw [hi] <;> norm_num)
    (fun i _ j _ => gap i j) 0 (1/3) (by norm_num) (fun _ _ => big_gap hb (hN.pos _))
  refine ⟨z, by simpa using hz, a, ha, ha', ?_⟩
  intro k
  obtain ⟨j,r,hr,he⟩ := hz' k (mem_univ k)
  have hf' := hf k (l k + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  exact ⟨j, _, hf'.1, by rw [he]; ring, hf'.2⟩

private theorem choose_multiplier (hb : 3 ≤ b) (hN : Ruler N)
    (y : Fin m → Word b m) (z a : ℝ) :
    ∃ t ∈ Set.Ico a (a+1/3), ∀ i k : Fin m, i < k →
      InArc b (scale b (N k) * (z + t * slot b (N i))) (y i k).val 1 := by
  let l := fun p : Fin m × Fin m => (y p.1 p.2).val - scale b (N p.2) * z
  obtain ⟨t,ht,h⟩ := interpolate (b := b) (by omega) (pairs m) (dist N) l (fun _ => 1)
    (dist_inj hN) (fun _ _ => by norm_num) (fun i _ j _ hij => by
      have hs := big_gap hb (Nat.sub_pos_of_lt hij)
      have hpos := scale_pos (show 2 ≤ b by omega) (dist N j - dist N i)
      linarith)
    a (1/3) (by norm_num) (fun p hp => big_gap hb (dist_pos hN p hp))
  refine ⟨t,ht,?_⟩
  intro i k hik
  obtain ⟨j,r,hr,he⟩ := h (i,k) (mem_filter.mpr ⟨mem_univ _,hik⟩)
  refine ⟨j,r,hr,?_⟩
  rw [mul_add, mul_left_comm (scale b (N k)) t, scale_mul_slot (by omega) (hN.mono
    (show i.val < k.val from hik)).le]
  dsimp [l,dist] at he
  linarith

theorem mixed_copy (hb : 3 ≤ b) (hN : Ruler N) (A : Finset (Word b m))
    (x : Word b m) (hx : x ∈ A) (hy : ∀ i, ∃ y ∈ A, CanStep x y i) :
    HasCopy N A := by
  have hb' : 2 ≤ b := by omega
  choose y hy hs using hy
  choose h hh he using fun k => (hs k).2
  obtain ⟨z,hz,a,ha,ha',hf⟩ := choose_center hb hN x h hh
  obtain ⟨t,ht,hpost⟩ := choose_multiplier hb hN y z a
  have ht' : t ∈ Set.Ico (1:ℝ) 2 := ⟨ha.trans ht.1, ht.2.trans_le ha'⟩
  have ht0 : 0 ≤ t := by linarith [ht'.1]
  refine ⟨z, ⟨⟨hz.1, by linarith [hz.2]⟩,x,hx,?_⟩, t, ht', ?_⟩
  · intro k
    obtain ⟨j,f,hf',hz',_⟩ := hf k
    exact (read_mod (mul_nonneg (scale_pos hb' _).le hz.1) hz'
      ⟨hf'.1,by linarith [hf'.2]⟩).trans (Nat.mod_eq_of_lt (x k).isLt)
  intro i
  have hz₀ := add_nonneg hz.1 (mul_nonneg ht0 (slot_pos hb' (N i)).le)
  let u := if him : i < m then y ⟨i, him⟩ else x
  refine ⟨⟨hz₀, ?_⟩, u, ?_, ?_⟩
  · nlinarith [hz.2, ht'.2, slot_ninth hb (hN.pos i)]
  · unfold u
    split
    · exact hy _
    · exact hx
  intro k
  have hv := mul_nonneg (scale_pos hb' (N k)).le hz₀
  obtain ⟨j,f,hf',hz',hf''⟩ := hf k
  rcases lt_trichotomy i k.val with hik | hik | hik
  · have him := hik.trans k.isLt
    obtain ⟨q,r,hr,heq⟩ := hpost ⟨i,him⟩ k hik
    simp only [u, him, dite_true]
    exact (read_mod hv heq hr).trans (Nat.mod_eq_of_lt (y _ k).isLt)
  · subst i
    simp only [u, k.isLt, dite_true, Fin.eta, he]
    refine read_mod (k := j) hv ?_ (hf'' t ht)
    rw [mul_add, hz', mul_left_comm (scale b (N k)) t, scale_mul_slot hb' le_rfl]
    simp only [Nat.sub_self, scale, pow_zero, Nat.cast_add]
    ring
  · have hu : u k = x k := by
      unfold u
      split
      next him => exact (hs ⟨i,him⟩).1 k hik
      next => rfl
    rw [hu, ← Nat.mod_eq_of_lt (x k).isLt]
    have hg := Nat.sub_pos_of_lt (hN.mono hik)
    have hr : f + t * slot b (N i - N k) ∈ Set.Ico (0:ℝ) 1 := by
      refine ⟨add_nonneg hf'.1 (mul_nonneg ht0 (slot_pos hb' _).le), ?_⟩
      nlinarith [hf'.2, ht'.2, slot_ninth hb hg]
    refine read_mod (k := j) hv ?_ hr
    rw [mul_add, hz', mul_left_comm (scale b (N k)) t, slot_scale hb' (hN.mono hik).le]
    ring

end Erdos120
