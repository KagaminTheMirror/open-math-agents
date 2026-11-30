import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R2

/-! Primes that are 2 mod 3, raised to an odd power, each contribute a factor 3. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R3_H3_R2.H2 := by
  intro P e
  let Q := P.filter fun p => p % 3 = 2 ∧ Odd (e p)
  have hpos : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := by
    intro _ _
    omega
  have hfac :
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
        ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hpos]
    induction P using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hs : ∀ p ∈ s, 1 + p ^ e p ≠ 0 := fun p hp => hpos p (Finset.mem_insert_of_mem hp)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih hs]
  have hone : ∀ p ∈ Q, 1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    have hp3 : p % 3 = 2 := (mem_filter.mp hp).2.1
    have ho : Odd (e p) := (mem_filter.mp hp).2.2
    have hpow : p ^ e p % 3 = 2 ^ e p % 3 := by
      rw [Nat.pow_mod, hp3]
    obtain ⟨k, hk⟩ := ho
    have htwo : 2 ^ e p % 3 = 2 := by
      rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      have hsq : (2 ^ 2) % 3 = 1 := by decide
      rw [hsq, Nat.one_pow]
    have hdvd : 3 ∣ 1 + p ^ e p := by
      have hmod : (1 + p ^ e p) % 3 = 0 := by
        rw [Nat.add_mod, hpow, htwo]
      exact Nat.dvd_of_mod_eq_zero hmod
    have hnz : 1 + p ^ e p ≠ 0 := by omega
    exact (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 3) hnz).mp hdvd
  have hcard : Q.card ≤ ∑ p ∈ Q, (1 + p ^ e p).factorization 3 := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun p hp => hone p hp
  have hsub :
      ∑ p ∈ Q, (1 + p ^ e p).factorization 3 ≤
        ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ P) fun _ _ _ => Nat.zero_le _
  exact hcard.trans (hsub.trans (le_of_eq hfac.symm))
