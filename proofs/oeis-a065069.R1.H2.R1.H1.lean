import OMAReductions.R_oeis_a065069_R1_H2_R1

-- Credit: @manolosake
-- Binary splitting for the factorial and fast doubling for Fibonacci numbers
-- keep the finite sieve entirely inside the Lean kernel.
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem OMA.solution : OMA.R_oeis_a065069_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a065069_R1_H2_R1.H1
  rw [Nat.fib_eq_fastFib, Nat.factorial_eq_factorialBinarySplitting]
  decide +kernel
