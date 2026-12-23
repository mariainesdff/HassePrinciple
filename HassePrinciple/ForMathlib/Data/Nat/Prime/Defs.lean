/-
Copyright (c) 2026 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/
module

public import Mathlib.Data.Nat.Prime.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Alternative definition of `Nat.Primes`

## Important declarations

* `Nat.Primes'`: the type of natural numbers that are prime
-/

@[expose] public section

assert_not_exists Ring

namespace Nat

variable {n : ℕ}

/-- The type of prime numbers -/
@[ext]
structure Primes' : Type where
  /-- The prime number `p`. -/
  p : ℕ
  prime : p.Prime
  deriving DecidableEq

namespace Primes'

instance : Repr Nat.Primes' :=
  ⟨fun p _ => repr p.p⟩

instance inhabitedPrimes' : Inhabited Primes' :=
  ⟨⟨2, prime_two⟩⟩

instance coeNat : Coe Nat.Primes' ℕ :=
  ⟨fun p ↦ p.p⟩

theorem coe_nat_injective : Function.Injective ((↑) : Nat.Primes' → ℕ) :=
  fun _ _ ↦ Primes'.ext

theorem coe_nat_inj (p q : Nat.Primes') : (p : ℕ) = (q : ℕ) ↔ p = q :=
  Primes'.ext_iff.symm

end Primes'

end Nat
