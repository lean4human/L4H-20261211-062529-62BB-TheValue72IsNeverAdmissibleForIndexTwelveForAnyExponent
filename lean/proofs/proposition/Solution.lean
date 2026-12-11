import Mathlib
import Target

/-!
Writing 12 = 2^2 * 3 and 72 = 2^3 * 3^2, an admissible relation 12^x * 72^y = c^n gives
2x + 3y = n * v₂(c) and x + 2y = n * v₃(c). Hence y = n * (2 v₃(c) - v₂(c)) is a multiple of n,
which is impossible for 1 ≤ y < n.
-/

theorem kagey72_val (a b : ℕ) :
    (2 ^ a * 3 ^ b).factorization 2 = a ∧ (2 ^ a * 3 ^ b).factorization 3 = b := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_pow,
    Nat.factorization_pow, Nat.prime_two.factorization, Nat.prime_three.factorization]
  simp

theorem kagey72_split (x y : ℕ) : 12 ^ x * 72 ^ y = 2 ^ (2 * x + 3 * y) * 3 ^ (x + 2 * y) := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num, show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]
  ring

theorem kagey72_not_adm (n : ℕ) : ¬ kageyAdm n 12 72 := by
  rintro ⟨x, y, c, hx1, hxn, hy1, hyn, hc, h⟩
  rw [kagey72_split] at h
  have h2 := congrArg (fun m => m.factorization 2) h
  have h3 := congrArg (fun m => m.factorization 3) h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (kagey72_val _ _).1,
    (kagey72_val _ _).2] at h2 h3
  have hdvd : n ∣ y := by
    have hsum : y + n * c.factorization 2 = n * (2 * c.factorization 3) := by
      rw [← h2]
      have : n * (2 * c.factorization 3) = 2 * (n * c.factorization 3) := by ring
      rw [this, ← h3]
      ring
    have : n ∣ y + n * c.factorization 2 := by
      rw [hsum]
      exact dvd_mul_right n _
    exact (Nat.dvd_add_left (dvd_mul_right n _)).mp this
  have := Nat.le_of_dvd (by omega) hdvd
  omega

theorem kagey72_primeFactors : (12 : ℕ).primeFactors = {2, 3} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hd, -⟩
    have hle : q ≤ 12 := Nat.le_of_dvd (by norm_num) hd
    interval_cases q <;> revert hq hd <;> norm_num
  · rintro (rfl | rfl) <;> norm_num

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun n _ => kagey72_not_adm n, ?_, ?_⟩
  · intro p hp h
    unfold kageyT at h
    by_cases hS : {m : ℕ | 12 < m ∧ kageyAdm p 12 m}.Nonempty
    · have hm := Nat.sInf_mem hS
      rw [h] at hm
      exact kagey72_not_adm p hm.2
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      rw [hS, Nat.sInf_empty] at h
      omega
  · rw [kagey72_primeFactors]
    decide
