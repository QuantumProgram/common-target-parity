import Mathlib

/-!
# Exact synthesis on a prescribed CNOT sequence

Each gap between CNOTs, including both ends, has a rotation slot on
each wire. Angles are measured in turns. A rotation by θ on a bit b
contributes -(θ/2)(-1)^b turns. Equality is up to one global phase.
-/
namespace CommonTargetParity.Synthesis

open Finset
noncomputable section

abbrev Input (n : ℕ) := Fin n → ZMod 2
abbrev Form (n : ℕ) := Input n →ₗ[ZMod 2] ZMod 2

variable {n : ℕ}

def bitSign (b : ZMod 2) : ℤ := if b = 0 then 1 else -1

def walsh (a : Form n) (x : Input n) : ℝ := bitSign (a x)

private theorem zero_sum (a : Form n) (ha : a ≠ 0) :
    ∑ x, walsh a x = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext h)
  have flip : ∀ b c : ZMod 2, c ≠ 0 → bitSign (b + c) = -bitSign b := by decide
  have shift (x : Input n) : walsh a (x + v) = -walsh a x := by
    simp only [walsh, map_add, flip _ _ hv, Int.cast_neg]
  have hs := Equiv.sum_comp (Equiv.addRight v) (walsh a)
  change ∑ x, walsh a (x + v) = ∑ x, walsh a x at hs
  simp_rw [shift, sum_neg_distrib] at hs
  linarith

theorem orthogonal (a b : Form n) (hne : a ≠ b) :
    ∑ x, walsh a x * walsh b x = 0 := by
  have prod : ∀ i j : ZMod 2, bitSign i * bitSign j = bitSign (i - j) := by decide
  have h (x : Input n) : walsh a x * walsh b x = walsh (a - b) x := by
    simp only [walsh, ← Int.cast_mul, prod, LinearMap.sub_apply]
  simp_rw [h]
  exact zero_sum _ (sub_ne_zero.mpr hne)

private theorem norm_sq (a : Form n) :
    ∑ x, walsh a x * walsh a x = (2 : ℝ)^n := by
  have h (x : Input n) : walsh a x * walsh a x = 1 := by
    by_cases e : a x = 0 <;> simp [walsh, bitSign, e]
  simp [h, Input, ZMod.card]

/-- The complex phase at a given number of turns. -/
def wave (r : ℝ) : ℂ := Complex.exp (r * (2 * Real.pi * Complex.I))

private theorem period {u v : ℝ} (h : wave u = wave v) :
    ∃ k : ℤ, u = v + k := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨k, Complex.ofReal_inj.mp ?_⟩
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_right_cancel₀ hp
  rw [Complex.ofReal_add, Complex.ofReal_intCast, add_mul]
  exact hk

def correlation (a : Form n) (f : Input n → ℝ) : ℝ :=
  ∑ x, walsh a x * f x

/-- Equal phases modulo a global phase give congruent unnormalized
Walsh projections at each nonconstant character. -/
theorem integral_difference (a : Form n) (ha : a ≠ 0) (f g : Input n → ℝ)
    (c : ℝ) (he : ∀ x, wave (f x) = wave (c + g x)) :
    ∃ k : ℤ, correlation a f = correlation a g + k := by
  choose z hz using fun x => period (he x)
  refine ⟨∑ x, bitSign (a x) * z x, ?_⟩
  unfold correlation
  simp_rw [hz, mul_add, sum_add_distrib]
  rw [← sum_mul, zero_sum a ha, zero_mul, zero_add]
  simp [walsh, Int.cast_sum]

/-- A missing row would give a nonintegral Walsh projection at this angle. -/
def protectedAngle (n : ℕ) (θ : ℝ) : Prop :=
  ¬ ∃ k : ℤ, (2 : ℝ)^n * θ / 2 = k

theorem third_protected (n : ℕ) : protectedAngle n (1/3) := by
  rintro ⟨k, hk⟩
  have e : (2 : ℝ)^n = 6 * (k : ℝ) := by linarith
  have ez : (2 : ℤ)^n = 6 * k := by exact_mod_cast e
  have em := congrArg (fun a : ℤ => (a : ZMod 3)) ez
  simp only [Int.cast_pow, Int.cast_mul, Int.cast_ofNat] at em
  rw [show (6 : ZMod 3) = 0 by decide, zero_mul] at em
  exact pow_ne_zero n (show (2 : ZMod 3) ≠ 0 by decide) em

/-- The target has one rotation per requested linear form. -/
def requested (S : Finset (Form n)) (θ : Form n → ℝ) (x : Input n) : ℝ :=
  ∑ a ∈ S, -(θ a) / 2 * walsh a x

theorem requested_correlation (S : Finset (Form n)) (θ : Form n → ℝ)
    {a : Form n} (ha : a ∈ S) :
    correlation a (requested S θ) = -((2 : ℝ)^n * θ a / 2) := by
  classical
  unfold correlation requested
  simp_rw [mul_sum]
  rw [sum_comm, sum_eq_single_of_mem a ha]
  · simp_rw [mul_left_comm (walsh a _) (-(θ a) / 2), ← mul_sum, norm_sq]
    ring
  · intro b _ hne
    simp_rw [mul_left_comm (walsh a _) (-(θ b) / 2), ← mul_sum, orthogonal a b hne.symm,
      mul_zero]

variable {ι : Type} [Fintype ι]

/-- An arbitrary rotation in each available slot. -/
def scheduled (row : ι → Form n) (α : ι → ℝ) (x : Input n) : ℝ :=
  ∑ i, -(α i) / 2 * walsh (row i) x

private theorem missing (row : ι → Form n) (α : ι → ℝ) (a : Form n)
    (hm : ∀ i, row i ≠ a) : correlation a (scheduled row α) = 0 := by
  unfold correlation scheduled
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  simp_rw [mul_left_comm (walsh a _) (-(α i) / 2), ← mul_sum,
    orthogonal a (row i) (hm i).symm, mul_zero]

theorem phase_schedule_iff (row : ι → Form n) (S : Finset (Form n))
    (θ : Form n → ℝ) (hn : ∀ a ∈ S, a ≠ 0)
    (hp : ∀ a ∈ S, protectedAngle n (θ a)) :
    (∃ (α : ι → ℝ) (c : ℝ), ∀ x,
      wave (scheduled row α x) = wave (c + requested S θ x)) ↔
    ∀ a ∈ S, ∃ i, row i = a := by
  classical
  constructor
  · rintro ⟨α, c, h⟩ a ha
    by_contra! hm
    obtain ⟨k, hk⟩ := integral_difference a (hn a ha) _ _ c h
    rw [missing row α a hm, requested_correlation S θ ha] at hk
    exact hp a ha ⟨k, by linarith⟩
  · intro cover
    choose pos hpos using fun a : S => cover a a.property
    let α (i : ι) := ∑ a : S, if pos a = i then θ a else 0
    refine ⟨α, 0, fun x => congrArg wave ?_⟩
    rw [zero_add]
    unfold scheduled requested
    simp only [α, ← sum_neg_distrib, sum_div, sum_mul]
    rw [sum_comm, ← sum_coe_sort S]
    apply sum_congr rfl
    intro a _
    rw [sum_eq_single (pos a)]
    · simp [hpos]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp

/-- All CNOTs are directed, with distinct control and target. -/
structure CX (n : ℕ) where
  control : Fin n
  target : Fin n
  distinct : control ≠ target

abbrev Rows (n : ℕ) := Fin n → Form n

def initial (i : Fin n) : Form n := LinearMap.proj i

def step (f : Rows n) (g : CX n) (j : Fin n) : Form n :=
  if j = g.target then f j + f g.control else f j

def frames (gs : List (CX n)) : List (Rows n) := gs.scanl step initial

abbrev Slot (gs : List (CX n)) := Fin (frames gs).length × Fin n

def label (gs : List (CX n)) (i : Slot gs) : Form n := (frames gs).get i.1 i.2

def covers (gs : List (CX n)) (S : Finset (Form n)) : Prop :=
  gs.foldl step initial = initial ∧ ∀ a ∈ S, ∃ i, label gs i = a

/-- Computational-basis semantics. The final bit string is unchanged
and the complex amplitude agrees up to the same global phase on all inputs. -/
def implements (gs : List (CX n)) (S : Finset (Form n)) (θ : Form n → ℝ) : Prop :=
  ∃ (α : Slot gs → ℝ) (c : ℝ), ∀ x : Input n,
    (fun j => gs.foldl step initial j x) = x ∧
    wave (scheduled (label gs) α x) = wave (c + requested S θ x)

theorem implements_iff (gs : List (CX n)) (S : Finset (Form n))
    (θ : Form n → ℝ) (hn : ∀ a ∈ S, a ≠ 0)
    (hp : ∀ a ∈ S, protectedAngle n (θ a)) :
    implements gs S θ ↔ covers gs S := by
  have he := phase_schedule_iff (label gs) S θ hn hp
  constructor
  · rintro ⟨α, c, h⟩
    refine ⟨?_, he.mp ⟨α, c, fun x => (h x).2⟩⟩
    funext j
    apply LinearMap.ext
    intro x
    exact congrFun (h x).1 j
  · rintro ⟨restore, visits⟩
    obtain ⟨α, c, h⟩ := he.mpr visits
    refine ⟨α, c, fun x => ⟨?_, h x⟩⟩
    rw [restore]
    rfl

/-- The same CNOT budgets are feasible under any constraint on the CNOT
sequence, including a common target or unrestricted targets. -/
theorem third_budget_iff (S : Finset (Form n)) (hn : ∀ a ∈ S, a ≠ 0)
    (allowed : List (CX n) → Prop) (budget : ℕ) :
    (∃ gs, allowed gs ∧ gs.length ≤ budget ∧ implements gs S (fun _ => 1/3)) ↔
    (∃ gs, allowed gs ∧ gs.length ≤ budget ∧ covers gs S) := by
  simp_rw [fun gs => implements_iff gs S (fun _ => 1/3) hn (fun _ _ => third_protected n)]

open scoped Classical in
/-- For a binary code translated by t, the phase vanishes off its orthogonal
complement. On the complement, the rotation angle is multiplied by |C|. -/
theorem code_phase (C : Finset (Form n)) (t : Form n)
    (closed : ∀ a ∈ C, ∀ b ∈ C, a + b ∈ C) (x : Input n) (θ : ℝ) :
    requested (C.image (t + ·)) (fun _ => θ) x =
      if ∀ a ∈ C, a x = 0 then -(θ / 2) * C.card * walsh t x else 0 := by
  classical
  unfold requested
  rw [sum_image (fun _ _ _ _ he => add_left_cancel he), ← mul_sum]
  split
  · next h =>
      have eq (a : Form n) (ha : a ∈ C) : walsh (t + a) x = walsh t x := by
        simp [walsh, h a ha]
      rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
      ring
  · next h =>
      push_neg at h
      obtain ⟨v, hv, hne⟩ := h
      have same : C.image (· + v) = C := by
        apply eq_of_subset_of_card_le
        · exact image_subset_iff.mpr fun a ha => closed a ha v hv
        · exact (card_image_of_injective C (add_left_injective v)).symm.le
      have flip : ∀ b c : ZMod 2, c ≠ 0 → bitSign (b + c) = -bitSign b := by decide
      have eq (a : Form n) : walsh (t + (a + v)) x = -walsh (t + a) x := by
        rw [← add_assoc]
        simp only [walsh, LinearMap.add_apply, flip _ _ hne, Int.cast_neg]
      have hs := sum_image (s := C) (f := fun a => walsh (t + a) x)
        (add_left_injective v).injOn
      rw [same] at hs
      simp_rw [eq, sum_neg_distrib] at hs
      exact mul_eq_zero_of_right _ (by linarith)

/-- On a given control input, the determinant and the first diagonal entry
determine the other entry. All equalities are between complex phases. -/
theorem lift_diagonal (d : ZMod 2 → ℂ) (p f : ℝ)
    (h0 : d 0 = wave f) (hd : d 0 * d 1 = wave (2 * p)) (b : ZMod 2) :
    d b = wave (p + (bitSign b : ℝ) * (f - p)) := by
  have hadd (a c : ℝ) : wave a * wave c = wave (a + c) := by
    simp [wave, add_mul, Complex.exp_add]
  have cases : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  rcases cases b with rfl | rfl
  · simpa [bitSign] using h0
  · apply mul_left_cancel₀ (show d 0 ≠ 0 by rw [h0]; exact Complex.exp_ne_zero _)
    rw [hd, h0, hadd]
    apply congrArg wave
    simp [bitSign]
    ring

#print axioms orthogonal
#print axioms integral_difference
#print axioms third_protected
#print axioms phase_schedule_iff
#print axioms implements_iff
#print axioms third_budget_iff
#print axioms code_phase
#print axioms lift_diagonal

end
end CommonTargetParity.Synthesis
