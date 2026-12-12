import Mathlib

/-! Counting estimates for the common-target parity problem.
Each label is a binary vector on h active controls. The tour inequality
uses a fixed successor map and every permutation of the labels. -/
namespace CommonTargetParity
open Finset Equiv

namespace Tour

variable {s h : ℕ}

def distance (u v : Fin h → Bool) : ℚ :=
  ∑ b, if u b = v b then (0 : ℚ) else 1

private theorem one_bit (a : Fin s → Bool) :
    2 * (∑ i, ∑ j, if a i = a j then (0 : ℚ) else 1) ≤ (s : ℚ)^2 := by
  let x (i : Fin s) : ℚ := if a i then 1 else 0
  have e (i j : Fin s) :
      (if a i = a j then (0 : ℚ) else 1) = x i + x j - 2 * x i * x j := by
    unfold x
    cases a i <;> cases a j <;> norm_num
  simp_rw [e, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [sq_nonneg ((s : ℚ) - 2 * ∑ i, x i)]

theorem pair_sum (v : Fin s → Fin h → Bool) :
    2 * (∑ i, ∑ j, distance (v i) (v j)) ≤ (h : ℚ) * s^2 := by
  unfold distance
  simp_rw [show ∀ i, (∑ j, ∑ b, if v i b = v j b then (0 : ℚ) else 1) =
                  ∑ b, ∑ j, if v i b = v j b then (0 : ℚ) else 1 from
             fun _ => sum_comm]
  rw [sum_comm, mul_sum]
  exact (sum_le_sum (fun b _ => one_bit (fun i => v i b))).trans_eq (by simp)

private theorem edge_sum (d : Fin s → Fin s → ℚ) (hd : ∀ i, d i i = 0)
    (i j : Fin s) (hne : j ≠ i) :
    ((s : ℚ) - 1) * (∑ p : Perm (Fin s), d (p i) (p j)) =
      ∑ p : Perm (Fin s), ∑ k, d (p i) (p k) := by
  have symm (k : Fin s) (hk : k ≠ i) :
      (∑ p : Perm (Fin s), d (p i) (p k)) = ∑ p : Perm (Fin s), d (p i) (p j) := by
    have eq := Equiv.sum_comp (Equiv.mulRight (Equiv.swap k j))
      (fun p : Perm (Fin s) => d (p i) (p k))
    simpa [Perm.mul_apply, Equiv.swap_apply_def, Ne.symm hk, Ne.symm hne] using eq.symm
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ i)]
  have hs : 1 ≤ s := Nat.succ_le_iff.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  rw [sum_congr (s₁ := univ.erase i) rfl (fun k hk => symm k (mem_erase.mp hk).1)]
  simp [hd, card_erase_of_mem, Nat.cast_sub hs]

/-- A cost bounded by every cyclic order is bounded by the mean tour cost.
The argument works for any successor function without fixed points. -/
theorem average_tour (v : Fin s → Fin h → Bool) (hs : 2 ≤ s)
    (next : Fin s → Fin s) (hn : ∀ i, next i ≠ i) (F : ℚ)
    (hF : ∀ p : Perm (Fin s), F ≤ ∑ i, distance (v (p i)) (v (p (next i)))) :
    2 * (s - 1 : ℚ) * F ≤ (h : ℚ) * s^2 := by
  let d (i j : Fin s) := distance (v i) (v j)
  have hd (i) : d i i = 0 := by simp [d, distance]
  have pos : (0 : ℚ) < Fintype.card (Perm (Fin s)) := by
    exact_mod_cast Fintype.card_pos
  have h1 : 1 ≤ (s : ℚ) := by exact_mod_cast (show 1 ≤ s by omega)
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = ∑ _ : Perm (Fin s), 2 * (s - 1 : ℚ) * F := by simp
    _ ≤ ∑ p : Perm (Fin s), 2 * (s - 1 : ℚ) * ∑ i, d (p i) (p (next i)) :=
      sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hF p) (by linarith)
    _ = 2 * ∑ i, ∑ p : Perm (Fin s), ∑ k, d (p i) (p k) := by
      rw [← mul_sum, sum_comm, mul_assoc]
      apply congrArg (2 * ·)
      rw [mul_sum]
      exact sum_congr rfl fun i _ => edge_sum d hd i _ (hn i)
    _ = ∑ p : Perm (Fin s), 2 * ∑ i, ∑ k, d (p i) (p k) := by
      rw [sum_comm, mul_sum]
    _ ≤ ∑ _ : Perm (Fin s), (h : ℚ) * s^2 :=
      sum_le_sum fun p _ => pair_sum (v ∘ p)
    _ = _ := by simp

/-- Put h active controls into the ratio bound. The hypotheses on U are
the mask-count and connectivity estimates proved in the paper. -/
theorem ratio_bound (v : Fin s → Fin h → Bool) (hs : 2 ≤ s)
    (next : Fin s → Fin s) (hn : ∀ i, next i ≠ i) (F U : ℚ)
    (hF : ∀ p : Perm (Fin s), F ≤ ∑ i, distance (v (p i)) (v (p (next i))))
    (hU : (s : ℚ) ≤ U) (ha : (h : ℚ) ≤ U) :
    F ≤ (h / 2 + 1 : ℚ) * U := by
  have h2 : (2 : ℚ) ≤ s := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (s - 1 : ℚ) by linarith)
  rw [← mul_assoc]
  apply (average_tour v hs next hn F hF).trans
  have ht : 0 ≤ (s - 1 : ℚ) := by linarith
  have hu : 0 ≤ U := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hU (show 0 ≤ (h : ℚ) * (s - 1) by positivity),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ (s : ℚ) by positivity),
    mul_nonneg (sub_nonneg.mpr h2) hu]

/-- In the diagonal synthesis proof, the projected tour has s vertices on
h participating controls. The circuit construction adds at most 2h gates
for the singleton masks. L is the unrestricted CNOT count. -/
theorem diagonal_bound (v : Fin s → Fin h → Bool) (hs : 2 ≤ s)
    (next : Fin s → Fin s) (hn : ∀ i, next i ≠ i) (F L cost : ℚ)
    (hF : ∀ p : Perm (Fin s), F ≤ ∑ i, distance (v (p i)) (v (p (next i))))
    (hsL : (s : ℚ) ≤ L) (hhL : (h : ℚ) ≤ L) (extra : cost ≤ F + 2 * h)
    (m : ℕ) (hm : h ≤ m) : cost ≤ (m / 2 + 3 : ℚ) * L := by
  have hp : 0 ≤ L := le_trans (Nat.cast_nonneg h) hhL
  have hmh : (h : ℚ) ≤ m := by exact_mod_cast hm
  linarith [ratio_bound v hs next hn F L hF hsL hhL, mul_le_mul_of_nonneg_right hmh hp]

/-- Every cyclic order of s distinct labels separated by D costs at least sD. -/
theorem separated_tour (v : Fin s → Fin h → Bool) (D : ℚ)
    (sep : ∀ i j, i ≠ j → D ≤ distance (v i) (v j))
    (next : Fin s → Fin s) (hn : ∀ i, next i ≠ i) (p : Perm (Fin s)) :
    s * D ≤ ∑ i, distance (v (p i)) (v (p (next i))) := by
  have he : (s : ℚ) * D = ∑ _ : Fin s, D := by simp
  rw [he]
  exact sum_le_sum fun i _ => sep _ _ (p.injective.ne (Ne.symm (hn i)))

/-- Cost comparison once a code with the specified distance and a
reversible basis preparation of cost k(D-1) have been constructed. -/
theorem code_ratio (D N k U : ℚ) (hD : 1 ≤ D) (hk : 0 ≤ k)
    (hN : 4 * D^2 ≤ N) (hU : 0 < U) (hcost : U ≤ N + 2*k*(D - 1)) :
    D - k/2 ≤ N * D / U := by
  have hd : 0 ≤ D := by linarith
  have hn : 0 ≤ N := by nlinarith
  by_cases hp : 0 ≤ D - k/2
  · rw [le_div_iff₀ hU]
    apply (mul_le_mul_of_nonneg_left hcost hp).trans
    nlinarith [mul_le_mul_of_nonneg_left hN hk, mul_nonneg hk hd,
      mul_nonneg (sq_nonneg k) (sub_nonneg.mpr hD)]
  · exact (le_of_not_ge hp).trans (by positivity)

#print axioms pair_sum
#print axioms average_tour
#print axioms ratio_bound
#print axioms diagonal_bound
#print axioms separated_tour
#print axioms code_ratio

end Tour
end CommonTargetParity
