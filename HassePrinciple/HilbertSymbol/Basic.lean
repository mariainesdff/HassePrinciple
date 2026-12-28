/-
Copyright (c) 2026 Nirvana Coppola, María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nirvana Coppola, María Inés de Frutos-Fernández
-/
module

public import HassePrinciple.Padics.Lemmas
public import HassePrinciple.QuadraticForm.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.RingTheory.LocalRing.LegendreSymbol
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.RingTheory.MvPolynomial.Tower

/-! # The Hilbert symbol -/

@[expose] public section

namespace ZMod

/-- The units mod 4 are only 1 and -1. -/
lemma units_four (u : (ZMod (2 ^ 2))ˣ) : u = 1 ∨ u = -1 := by
  decide +revert

/-- The units mod 8 are only 1, -1, 3 and -3. -/
lemma units_eight (u : (ZMod (2 ^ 3))ˣ) : u = 1 ∨ u = -1 ∨
    u = ⟨3, 3, by aesop, by aesop⟩ ∨ u = -⟨3, 3, by aesop, by aesop⟩ := by
  decide +revert

end ZMod

-- Notation:

namespace PadicInt

/-- epsilon(u) is the class modulo 2 of (u - 1) / 2. -/
noncomputable abbrev epsilon (u : (PadicInt 2)ˣ) : ℤ :=
  if Units.map (toZModPow 2).toMonoidHom u = 1 then 0 else 1

/-- epsilon only takes the values 0 and 1 -/
lemma epsilon_eq_zero_or_one {u : (PadicInt 2)ˣ} : epsilon u = 0 ∨ epsilon u = 1 := by grind

/-- epsilon is not 0 if and only if it is 1. -/
lemma epsilon_ne_zero_iff_eq_one {u : (PadicInt 2)ˣ} : ¬(epsilon u = 0) ↔ epsilon u = 1 := by grind

/-- epsilon maps products to sums modulo 2. -/
lemma epsilon_hom_mod2 {u v : (PadicInt 2)ˣ} :
    (epsilon (u * v) : ZMod 2) = (epsilon u + epsilon v : ZMod 2) := by
  rcases ZMod.units_four (Units.map (toZModPow 2).toMonoidHom u) with h
  rcases ZMod.units_four (Units.map (toZModPow 2).toMonoidHom v) with h'
  aesop

/-- epsilon is 0 on squares. -/
lemma epsilon_of_square {u : (PadicInt 2)ˣ} : epsilon (u ^ 2) = 0 := by
  have : (epsilon (u ^ 2) : ZMod 2) = 0 := by
    rw [pow_two, epsilon_hom_mod2]
    aesop
  by_contra
  simp only [epsilon_ne_zero_iff_eq_one] at this
  aesop

/-- omega(u) is the class modulo 2 of (u ^ 2 - 1) / 8. -/
noncomputable abbrev omega (u : (PadicInt 2)ˣ) : ℤ :=
  if Units.map (toZModPow 3).toMonoidHom u = 1 ∨
    Units.map (toZModPow 3).toMonoidHom u = -1 then 0 else 1

/-- omega only takes the values 0 and 1 -/
lemma omega_eq_zero_or_one {u : (PadicInt 2)ˣ} : omega u = 0 ∨ omega u = 1 := by grind

/-- omega is not 0 if and only if it is 1. -/
lemma omega_ne_zero_iff_eq_one {u : (PadicInt 2)ˣ} : ¬(omega u = 0) ↔ omega u = 1 := by grind

/-- omega maps products to sums modulo 2. -/
lemma omega_hom_mod2 {u v : (PadicInt 2)ˣ} :
    (omega (u * v) : ZMod 2) = (omega u + omega v : ZMod 2) := by
  simp
  rcases ZMod.units_eight (Units.map (toZModPow 3).toMonoidHom u) with h
  rcases ZMod.units_eight (Units.map (toZModPow 3).toMonoidHom v) with h'
  aesop

/-- omega is 0 on squares. -/
lemma omega_of_square {u : (PadicInt 2)ˣ} : omega (u ^ 2) = 0 := by
  have : (omega (u ^ 2) : ZMod 2) = 0 := by
    rw [pow_two, omega_hom_mod2]
    aesop
  by_contra
  simp only [omega_ne_zero_iff_eq_one] at this
  aesop

end PadicInt

-- `k` is a field and typically will be either `ℝ` or `ℚ_[p]`, but we need less for the definition.

/-- The Hilbert symbol of a and b in k is defined as 0 if either a or b is 0, and it is 1 if there
is a nontrivial solution to the equation `z^2 - a*x^2 - b*y^2 = 0`, and -1 otherwise. -/
noncomputable def hilbertSym {k : Type*} [Field k] (a b : k) : ℤ := by
  classical exact if a = 0 ∨ b = 0 then 0
    else if ∃ z x y : k, (z, x, y) ≠ (0, 0, 0) ∧ z ^ 2 - a * x ^ 2 - b * y ^ 2 = 0 then 1
    else -1

namespace hilbertSym

section Field

variable {k : Type*} [Field k] {a b a' b' : k}

lemma eq_one_or_neg_one_of_ne_zero (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym a b = 1 ∨ hilbertSym a b = -1 := by
  simp only [hilbertSym, ha, hb, false_or, ite_false]
  split_ifs <;> tauto

/-- If `a` and `b` are nonzero, then `hilbertSym a b` is nonzero. -/
lemma ne_zero_of_ne_zero (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSym a b ≠ 0 := by
  simp [hilbertSym, ha, hb]
  split_ifs <;> simp

/-- The Hilbert Symbol `hilbertSym a b` is 1 if and only if there is a nontrivial solution to
`z ^ 2 - a * x ^ 2 - b * y ^ 2 = 0`. -/
lemma eq_one_iff_exists_solution (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSym a b = 1 ↔
    ∃ z x y : k, (z, x, y) ≠ (0, 0, 0) ∧ z ^ 2 - a * x ^ 2 - b * y ^ 2 = 0 :=
  ⟨fun h ↦ by simpa [ha, hb, hilbertSym] using h, fun h ↦ by simpa [ha, hb, hilbertSym] using h⟩

/-- If `a` and `b` are multiplied by a square, the Hilbert symbol is unchanged. -/
lemma mul_square_eq (ha' : a' ≠ 0) (hb' : b' ≠ 0) :
    hilbertSym (a * a' ^ 2) (b * b' ^ 2) = hilbertSym a b := by
  simp only [hilbertSym, mul_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      pow_eq_zero_iff, Prod.mk.injEq, not_and, Int.reduceNeg]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · simp only [mul_eq_zero, ha, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
        false_or, hb, Prod.mk.injEq, not_and, Int.reduceNeg, or_self, ↓reduceIte]
      rw [ite_eq_right (by aesop)]
      split_ifs with h h' h'
      · rfl
      · obtain ⟨z, x, y, h0, heq⟩ := h
        exact h' ⟨z, (a' * x), (b' * y), by aesop, by rw [← heq]; ring⟩
      · obtain ⟨z, x, y, h0, heq⟩ := h'
        apply h ⟨ z, (1/a'*x), (1/b'*y), by aesop, by field_simp; rw [heq]⟩
      · rfl

/-- Special case of `mul_square_eq`. -/
@[simp]
lemma mul_left_square_eq (ha' : a' ≠ 0) :
    hilbertSym (a * a' ^ 2) b = hilbertSym a b := by
  nth_rw 1 [← mul_one b]
  rw [← one_pow 2, mul_square_eq ha' one_ne_zero]

/-- Special case of `mul_square_eq`. -/
@[simp]
lemma mul_right_square_eq (hb' : b' ≠ 0) :
    hilbertSym a (b * b' ^ 2) = hilbertSym a b := by
  nth_rw 1 [← mul_one a]
  rw [← one_pow 2, mul_square_eq one_ne_zero hb']

/-- The Hilbert symbol is commutative. -/
lemma comm : hilbertSym a b = hilbertSym b a := by
  simp only [hilbertSym, ne_eq, Prod.mk.injEq, not_and, Int.reduceNeg]
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · simp only [ha, hb, or_self, ↓reduceIte, Prod.mk.injEq, not_and, Int.reduceNeg]
      split_ifs with h h' h'
      · rfl
      · obtain ⟨z, x, y, h0, heq⟩ := h
        exact h' ⟨z, y, x, by aesop, by rw [← heq]; ring⟩
      · obtain ⟨z, x, y, h0, heq⟩ := h'
        exact h ⟨z, y, x, by aesop, by rw [← heq]; ring⟩
      · rfl

/-
# Basic properties of the Hilbert symbol
-/

/-- The Hilbert symbol of a and b (both nonzero) equals 1 if and only if a is a norm from the
quadratic algebra `QuadraticAlgebra k b 0`. -/
theorem eq_one_iff (ha : a ≠ 0) (hb : b ≠ 0) (hc : ¬IsSquare b) :
    hilbertSym a b = 1 ↔ ∃ t : QuadraticAlgebra k b 0, a = QuadraticAlgebra.norm t := by
  rw [hilbertSym, ite_eq_right (by simp [ha, hb])]
  refine ⟨fun hhilb ↦ ?_, fun hnorm ↦ ?_⟩
  · simp only [ne_eq, Prod.mk.injEq, not_and, Int.reduceNeg, ite_eq_left_iff, not_exists,
      reduceCtorEq, imp_false, not_forall, not_not] at hhilb
    obtain ⟨z, x, y, hnonzero, heq⟩ := hhilb
    use (QuadraticAlgebra.mk (z/x) (y/x))
    symm
    rw [sub_eq_zero] at heq
    have hx : x ≠ 0 := by
      contrapose heq
      contrapose hc
      use z / y
      grind
    calc QuadraticAlgebra.norm { re := z / x, im := y / x }
      _ = z / x * (z / x) - b * (y / x) * (y / x) := by simp [QuadraticAlgebra.norm]
      _ = (z ^ 2 - b * y ^ 2) / x ^ 2 := by ring
      _ = a := by
        rw [← heq, sub_sub_cancel]
        field_simp
  · rw [ite_eq_left]
    obtain ⟨⟨p, q⟩, hnorm'⟩ := hnorm
    use p, 1, q, by aesop
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero] at hnorm'
    rw [hnorm']
    ring

open QuadraticForm in
theorem eq_one_iff_represents_one {k : Type*} [Field k] [Invertible (2 : k)]
    {w : Fin 2 → k} (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0) :
    hilbertSym (w 0) (w 1) = 1 ↔ (weightedSumSquares k w).represents (1 : kˣ) := by
  have hdef : hilbertSym (w 0 : k) (w 1) = 1 ↔
      ∃ z x y : k, (z, x, y) ≠ (0, 0, 0) ∧ w 0 * x ^ 2 + w 1 * y ^ 2 - z ^ 2 = 0 := by
    simp [hilbertSym, hw0, hw1]
    grind
  rw [hdef, (represents_iff_sub_isotropic ((QuadraticMap.nondegenerate_iff_map_basis_ne_zero
    (weightedSumSquares_isOrthoᵢ_basisFun w)).mpr (by simp [hw0, hw1]))) 1,
    ← QuadraticMap.represents_zero_iff_isotropic]
  refine ⟨fun ⟨z, x, y, hne, hrep⟩ ↦
      ⟨(![x, y], ![z]), ⟨by simpa [pow_two, Units.smul_def, sub_eq_add_neg] using hrep, by aesop⟩⟩,
    fun ⟨x, ⟨hrep, hne⟩⟩ ↦
      ⟨x.2 0, x.1 0, x.1 1, ?_, by simpa [pow_two, Units.smul_def, sub_eq_add_neg] using hrep⟩⟩
  simp [Prod.ext_iff, funext_iff] at hne
  grind

/-- The Hilbert symbol of a and b (both nonzero) equals 1 if b is a square. -/
@[simp]
theorem eq_one_of_right_square (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSym a (b ^ 2) = 1 := by
  rw [hilbertSym, ite_eq_right (by aesop), ite_eq_left]
  use b, 0, 1
  aesop

/-- The Hilbert symbol of a and b (both nonzero) equals 1 if a is a square. -/
@[simp]
theorem eq_one_of_left_square (ha : a ≠ 0) (hb : b ≠ 0) : hilbertSym (a ^ 2) b = 1 := by
  rw [comm, eq_one_of_right_square hb ha]

/-- The Hilbert symbol of a and -a, with a nonzero, equals 1. -/
@[simp]
theorem right_neg_self_eq_one (ha : a ≠ 0) : hilbertSym a (-a) = 1 := by
  rw [hilbertSym, ite_eq_right (by simp [ha]), ite_eq_left]
  use 0, 1, 1
  aesop

/-- The Hilbert symbol of a and 1-a, with a different from 0 and 1, equals 1. -/
@[simp]
theorem right_one_minus_self_eq_one (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    hilbertSym a (1 - a) = 1 := by
  rw [hilbertSym, ite_eq_right (by simp [ha0, sub_ne_zero.mpr ha1.symm]), ite_eq_left]
  use 1, 1, 1
  aesop

/-- If both a and b are nonzero, the Hilbert symbol of a and b must be either 1 or -1. -/
theorem eq_one_or_neg_one (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym a b = 1 ∨ hilbertSym a b = -1 := by
  rw [hilbertSym]
  split_ifs <;> aesop

/-- If both a and b are nonzero, the Hilbert symbol of a and b is -1 if and only if it is not 1. -/
theorem eq_neg_one_iff_not_one (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym a b = -1 ↔ ¬hilbertSym a b = 1 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have := eq_one_or_neg_one ha hb
  aesop

/-- If both `a` and `b` are nonzero, the Hilbert symbol of `a` and `b` is `1` if and only if it
  is not `-1`. -/
theorem eq_one_iff_ne_neg_one (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym a b = 1 ↔ hilbertSym a b ≠ -1 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have := eq_one_or_neg_one ha hb
  tauto

/-- If the Hilbert symbol of a and b equals 1, then the Hilbert symbol of a and b * b' equals the
Hilbert symbol of a and b'. -/
@[simp]
theorem right_mul_eq_of_eq_one (hab : hilbertSym a b = 1) :
    hilbertSym a (b * b') = hilbertSym a b' := by
  by_cases hb' : b' = 0
  · aesop
  · have ⟨hanzero, hbnzero⟩ : a ≠ 0 ∧ b ≠ 0 := by
      rw [hilbertSym] at hab
      aesop
    by_cases ha : IsSquare a
    · obtain ⟨sqrta, sqrtadef⟩ := ha
      simp [sqrtadef, ← pow_two, comm]
      aesop
    · have Hab : Fact (∀ r : k, r ^ 2 ≠ a + 0 * r) := by
        rw [fact_iff]
        intro r
        simp only [zero_mul, add_zero, ne_eq]
        contrapose ha
        use r
        grind
      rw [comm, eq_one_iff hbnzero hanzero ha] at hab
      obtain ⟨t, ht⟩ := hab
      rw [hilbertSym, hilbertSym]
      split_ifs <;> try grind
      · have ⟨tt', htt'⟩ : ∃ tt' : QuadraticAlgebra k a 0, b * b' = QuadraticAlgebra.norm tt' := by
          rw [← eq_one_iff, hilbertSym]
          · split_ifs <;> grind
          all_goals aesop
        have : ∃ t' : QuadraticAlgebra k a 0, b' = QuadraticAlgebra.norm t' := by
          use tt' * (1 / t)
          simp [map_mul, ← htt', ht]
          field_simp
          rw [← map_mul]
          grind
        rw [← eq_one_iff hb' hanzero ha, hilbertSym, ite_eq_right (by aesop)] at this
        grind
      · have ⟨t', ht'⟩ : ∃ t' : QuadraticAlgebra k a 0, b' = QuadraticAlgebra.norm t' := by
          rw [← eq_one_iff, hilbertSym]
          · split_ifs <;> grind
          all_goals aesop
        have : ∃ tt' : QuadraticAlgebra k a 0, b * b' = QuadraticAlgebra.norm tt' := by
          use t * t'
          simp [map_mul, ht, ht']
        rw [← eq_one_iff (by aesop) hanzero ha, hilbertSym, ite_eq_right (by aesop)] at this
        simp only [ite_eq_left_iff] at this
        grind

@[simp]
theorem left_mul_eq_of_eq_one (hab : hilbertSym a b = 1) :
    hilbertSym (a * a') b = hilbertSym a b * hilbertSym a' b := by
  simp [comm, right_mul_eq_of_eq_one (by rwa [comm] at hab : hilbertSym b a = 1), hab]

/-- The Hilbert symbol of a and -a*b, equals the Hilbert symbol of a and b. -/
@[simp]
theorem right_neg_mul : hilbertSym a (- (a * b)) = hilbertSym a b := by
  by_cases hzero : a = 0
  · simp [hzero, hilbertSym]
  · rw [← neg_mul]
    exact right_mul_eq_of_eq_one (right_neg_self_eq_one hzero)

@[simp]
theorem left_neg_mul : hilbertSym (- (a * b)) b = hilbertSym a b := by
  rw [comm, mul_comm a, right_neg_mul, comm]

/-- If a is different from 1, then the Hilbert symbol of a and (1-a)*b equals the Hilbert symbol of
a and b. -/
@[simp]
theorem right_minus_self_mul (ha : a ≠ 1) :
    hilbertSym a ((1 - a) * b) = hilbertSym a b := by
  by_cases hzero : a = 0 <;> aesop

/-- Hilbert symbol with 1 is 1. Needed for the n = 1 base case in Hilbert reciprocity -/
lemma one_right (ha : a ≠ 0) : hilbertSym a 1 = 1 := by
  rw [← one_pow 2, eq_one_of_right_square ha one_ne_zero]

variable (k) in
/-- We say that `HasBilinHilbertSym k` if the Hilbert symbol on `k` is bilinear, i.e., if
`hilbertSym (a * a') b = hilbertSym a b * hilbertSym a' b` for all `a, a', b` in `k`.
Note that, by the commutativity property of the Hilbert symbol, this also implies
`hilbertSym a (b * b') = hilbertSym a b * hilbertSym a b'` for all `a, b, b'` in k. -/
class HasBilinHilbertSym : Prop where
  mul_left_eq {a a' b : k} : hilbertSym (a * a') b = hilbertSym a b * hilbertSym a' b

namespace HasBilinHilbertSym

variable [HasBilinHilbertSym k]

lemma mul_right_eq : hilbertSym a (b * b') = hilbertSym a b * hilbertSym a b' := by
  rw [comm, mul_left_eq, comm, comm (b := b')]

lemma prod_right_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → k) :
    hilbertSym a (∏ i ∈ s, f i) = ∏ i ∈ s, hilbertSym a (f i) := by
  by_cases ha : a = 0
  · simp [hilbertSym, ha, zero_pow hs.card_ne_zero]
  let h : k →* ℤ := {
    toFun b      := hilbertSym a b
    map_one'     := one_right ha
    map_mul' _ _ := mul_right_eq }
  exact map_prod h f s

lemma prod_left_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → k) :
    hilbertSym (∏ i ∈ s, f i) b = ∏ i ∈ s, hilbertSym (f i)  b := by
  rw [comm, prod_right_eq (s := s) hs f, Finset.prod_congr rfl fun i hi ↦ comm]

end HasBilinHilbertSym

end Field

/-
## Local properties: computation of the Hilbert symbol in the real and p-adic cases
-/

section Real

variable {a b a' b' : ℝ}

/-- If k = ℝ, and a and b are nonzero, then the Hilbert symbol equals 1 if and only if either a or
b is positive. -/
theorem real_eq (ha : a ≠ 0) (hb : b ≠ 0) :
    hilbertSym a b = if 0 < a ∨ 0 < b then 1 else -1 := by
  split_ifs with h
  · wlog ha_pos : 0 < a with h1
    · rw [comm, h1 hb ha (by tauto) (by tauto)]
    simp only [hilbertSym, ha, hb, or_self, reduceIte, ne_eq, Prod.mk.injEq, not_and,
      Int.reduceNeg, ite_eq_left_iff, not_exists, reduceCtorEq, imp_false, not_forall,
      Decidable.not_not]
    exact ⟨Real.sqrt a, 1, 0, by simp, by simp [Real.sq_sqrt (by linarith)]⟩
  · simp only [not_or, not_lt] at h
    simp only [hilbertSym, ha, hb, or_self, ↓reduceIte, ne_eq, Prod.mk.injEq, not_and, sub_sub,
      Int.reduceNeg, ite_eq_right_iff, reduceCtorEq, imp_false, not_exists,
      sub_eq_add_neg _ ( _ + _)]
    intro z x y h0
    have : 0 ≤ z ^ 2 := by positivity
    have {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hadd : r + s = 0) : r = 0 ∧ s = 0 :=
      (add_eq_zero_iff_of_nonneg hr hs).mp hadd
    have : 0 ≤ -a * x^2 := by positivity [Left.nonneg_neg_iff.mpr h.1]
    have : 0 ≤ -b * y^2 := by positivity [Left.nonneg_neg_iff.mpr h.2]
    grind

instance _root_.Real.instHasBilinHilbertSym : HasBilinHilbertSym ℝ where
  mul_left_eq {a a' b} := by
    by_cases h0 : a = 0 ∨ a' = 0 ∨ b = 0
    · rcases h0 with h0 | h0 | h0 <;> simp [hilbertSym, h0]
    · simp  only [not_or] at h0
      obtain ⟨ha, ha', hb⟩ := h0
      rw [real_eq ha hb, real_eq ha' hb, real_eq (by positivity) hb]
      rcases lt_or_gt_of_ne (Ne.symm ha) with ha | ha
      · simp [ha]
      · by_cases hb0 : 0 < b
        · simp [hb0]
        · simp [not_lt.mpr ha.le, hb0]
          by_cases ha'0 : 0 < a'
          · simp [ha'0, ha.le]
          · simp [ha'0, mul_pos_of_neg_of_neg ha (lt_of_le_of_ne (not_lt.mp ha'0) ha')]

end Real

section Padic

variable {p : ℕ} [hp : Fact (Nat.Prime p)] {a b a' b' : (ℚ_[p])}

open Padic PadicInt IsLocalRing
section odd

variable (hp2 : p ≠ 2) (ha : a ≠ 0) (hb : b ≠ 0)

noncomputable instance : Fintype (IsLocalRing.ResidueField ℤ_[p]) :=
  Fintype.ofEquiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv

open MvPolynomial

lemma Chevalley_helper {f : (MvPolynomial (Fin 3) (ZMod p))}
(hf0 : eval 0 f = 0) (h₂ : p ∣ Fintype.card {x : Fin 3 → (ZMod p) // MvPolynomial.eval x f = 0}) :
    (∃ u : Fin 3 → (ZMod p), u ≠ 0 ∧ MvPolynomial.aeval u f = 0) := by
  let S := {x : Fin 3 → ZMod p // eval x f = 0}
  simp only [aeval_eq_eval]
  have hS_pos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨0, hf0⟩⟩
  have hS_one : 1 < Fintype.card S := by
    have hp := (Fact.out : p.Prime).one_lt
    exact lt_of_lt_of_le hp (Nat.le_of_dvd hS_pos h₂)
  obtain ⟨⟨w, hw⟩, hw_ne⟩ := Fintype.exists_ne_of_one_lt_card hS_one ⟨0, hf0⟩
  refine ⟨w, ?_, ?_⟩
  · rintro rfl
    exact hw_ne rfl
  · simpa [aeval_def, eval_eq'] using hw

lemma Hensel_helper {g : (MvPolynomial (Fin 3) ℤ_[p])} {u : Fin 3 → (ZMod p)}
    (h : u ≠ 0 ∧ MvPolynomial.aeval u (map (PadicInt.toZMod) g) = 0) :
    (∃ v : Fin 3 → ℤ_[p], toZMod ∘ v = u ∧ ((eval v) g = 0 ∨ 1 ≤ valuation
    (MvPolynomial.aeval v g))) := by
  obtain ⟨h₆,h₄⟩ := h
  let y : Fin 3 → ℤ_[p] := fun i => ((u i).val : ℤ_[p])
  have h₁: toZMod (MvPolynomial.aeval y g) = MvPolynomial.aeval u (map (PadicInt.toZMod) g) := by
    simp only [aeval_eq_eval, eval_map]
    rw [eval₂_comp]
    congr 1
    ext i
    simp only [Function.comp_apply]
    rw [map_natCast]
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  have h₂ : toZMod ∘ y = u := by
    unfold y
    funext i
    simp
  have h₃ : ((eval y) g = 0 ∨ 1 ≤ valuation (MvPolynomial.aeval y g)) := by
    rw [or_iff_not_imp_left]
    intro hleft
    change (eval y) g ≠ 0 at hleft
    have : (MvPolynomial.aeval u (map (PadicInt.toZMod) g)) = 0 ↔
      1 ≤ valuation (MvPolynomial.aeval y g) := by
      rw [← h₁]
      simp only [aeval_eq_eval]
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
      rw [maximalIdeal_eq_span_p]
      rw [← PadicInt.mem_span_pow_iff_le_valuation]
      · rw [pow_one]
      · have : (eval y) g ≠ 0 := by exact hleft
        exact this
    rw [this] at h₄
    exact h₄
  exact ⟨y, h₂, h₃⟩

lemma val_helper {v z : ℤ_[p]} (h : 1 ≤ ↑(z - v).valuation) : toZMod z = toZMod v := by
  rw [← sub_eq_zero, ← map_sub]
  refine p_dvd_iff_toZMod_eq_zero.mp ?_
  by_cases h1 : z - v = 0
  · simp [h1]
  · rw [← norm_lt_one_iff_dvd]
    rw [norm_eq_zpow_neg_valuation h1]
    refine (zpow_lt_one_iff_right₀ ?_).mpr ?_
    · exact Nat.one_lt_cast.mpr hp.out.one_lt
    · omega

lemma val_helper2 {z : ℤ_[p]} (h : (toZMod z) ≠ 0) : z.valuation = 0 := by
  have hz : z ≠ 0 := (ne_of_apply_ne toZMod (by rwa [map_zero]))
  have : IsUnit z := by
    rw [PadicInt.isUnit_iff, le_antisymm_iff]
    refine ⟨PadicInt.norm_le_one z, ?_⟩
    rw [← not_lt, PadicInt.norm_lt_one_iff_dvd]
    rintro ⟨a, ha⟩
    apply h
    rw [ha, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [isUnit_iff] at this
  rw [PadicInt.norm_eq_zpow_neg_valuation hz] at this
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hp_one : (p : ℝ) ≠ 1 := Nat.cast_ne_one.mpr hp.out.ne_one
  rw [zpow_eq_one_iff_right₀ hp_pos.le hp_one] at this
  exact Eq.symm ((fun {a b} ↦ Int.negSucc_add_one_eq_neg_ofNat_iff.mp) (id (Eq.symm this)))

include hp2 in
/-- Main theorem for odd p, case v(a)=0, v(b)=0. -/
lemma odd_padic_unitPart_unitPart :
    hilbertSym (unitPart (Units.mk0 a ha) : ℚ_[p]) (unitPart (Units.mk0 b hb)) = 1 := by
  let g : (MvPolynomial (Fin 3) ℤ_[p]) := X 0 ^ 2 - C (unitPart (Units.mk0 a ha) : ℤ_[p]) * X 1 ^ 2
    - C (unitPart (Units.mk0 b hb) : ℤ_[p]) * X 2 ^ 2
  let gF : (MvPolynomial (Fin 3) (ZMod p)) := map (PadicInt.toZMod) g
  let gQ : (MvPolynomial (Fin 3) ℚ_[p]) := map (algebraMap ℤ_[p] ℚ_[p]) g
  let gQ' : MvPolynomial (Fin 3) ℚ_[p] := X 0 ^ 2 - C (unitPart (Units.mk0 a ha) : ℚ_[p])
      * X 1 ^ 2 - C ↑↑(unitPart (Units.mk0 b hb)) * X 2 ^ 2
  have hgQ : gQ = gQ' := by
    rw [MvPolynomial.ext_iff]
    unfold gQ gQ'
    intro m
    congr 1
    simp [g]
  have h₁ : gF.totalDegree ≤ 2 := by
    have : g.totalDegree ≤ 2 := by
      refine IsHomogeneous.totalDegree_le ?_
      dsimp only [g]
      refine (IsHomogeneous.sub ?_ ?_).sub ?_
      · exact isHomogeneous_X_pow 0 2
      · exact (isHomogeneous_X_pow 1 2).C_mul _
      · exact (isHomogeneous_X_pow 2 2).C_mul _
    apply (Finset.sup_mono (support_map_subset _ _)).trans this
  unfold hilbertSym
  simp only [coe_eq_zero, Units.ne_zero, or_self, ↓reduceIte, ne_eq, Prod.mk.injEq, not_and,
    Int.reduceNeg, ite_eq_left_iff, not_exists, reduceCtorEq, imp_false, not_forall, not_not]
  simp only [exists_prop]
  suffices ∃ z : Fin 3 → ℚ_[p], z ≠ 0 ∧ aeval z gQ' = 0 by
    rcases this with ⟨z, hz_ne, hz_eval⟩
    refine ⟨z 0, z 1, z 2, ?_, ?_⟩
    · intro h0 h1 h2
      apply hz_ne
      ext i
      fin_cases i <;> simp [h0, h1, h2]
    · simpa [gQ'] using hz_eval
  have h₂ : p ∣ Fintype.card {x : Fin 3 → (ZMod p) // MvPolynomial.eval x gF = 0 } := by
    exact char_dvd_card_solutions p (Nat.lt_succ_of_le h₁)
  have h₃ : ∃ u : Fin 3 → (ZMod p), u ≠ 0 ∧ MvPolynomial.aeval u gF = 0 := by
    let S := {u : Fin 3 → ZMod p // eval u gF = 0}
    simp only [aeval_eq_eval]
    have hg0 : eval 0 g = 0 := by simp [g]
    have hf0 : eval 0 gF = 0 := by
      dsimp [gF]
      rw [eval_zero, constantCoeff_map, ← eval_zero, hg0, map_zero]
    exact Chevalley_helper hf0 h₂
  obtain ⟨u, h₃⟩ := h₃
  have : u ≠ 0 := by exact h₃.left
  rw [Function.ne_iff] at this
  obtain ⟨ii, hu_ne⟩ := this
  have h₄ : (∃ v : Fin 3 → ℤ_[p], toZMod ∘ v = u ∧ ((eval v) g = 0 ∨
    1 ≤ valuation (MvPolynomial.aeval v g))) := by exact Hensel_helper h₃
  obtain ⟨v, h₄left, h₄right⟩ := h₄
  have h₅ : v ≠ 0 := by
    rw [ne_eq, ← h₄left, ← ne_eq] at hu_ne
    refine mt (fun h => ?_) hu_ne
    simp [h]
  have hv_ne : toZMod (v ii) ≠ 0 := by
    have : toZMod (v ii) = (u ii) := by exact congr_fun h₄left ii
    rw [this]
    exact hu_ne
  have h₆ : (v ii) ≠ 0 := (ne_of_apply_ne toZMod (by rwa [map_zero]))
  have hx : ∃ x : Fin 3 → ℚ_[p], x ≠ 0 ∧ MvPolynomial.aeval x gQ = 0 := by
    rcases h₄right with h_eval | h_hensel
    · let x : Fin 3 → ℚ_[p] := fun i => ((v i) : ℚ_[p])
      have : x ≠ 0 ∧ MvPolynomial.aeval x gQ = 0 := by
        constructor
        · unfold x
          have h₇ : ((v ii) : ℚ_[p]) ≠ 0 := by exact coe_ne_zero.mpr h₆
          rw [Function.ne_iff]
          exact ⟨ii, h₇⟩
        · unfold gQ
          rw [aeval_map_algebraMap]
          exact (aeval_algebraMap_eq_zero_iff ℚ_[p] v g).mpr h_eval
      exact ⟨x, this⟩
    · have hk : (0 : ℤ) ≤ 2 * 0 ∧ (2 : ℤ) * 0 < 1 := by tauto
      have h₇ : (1 : ℤ) ≤ valuation (MvPolynomial.aeval v g) := by
        simp only [Nat.one_le_cast]
        exact h_hensel
      have h₈ : (valuation (MvPolynomial.aeval v (MvPolynomial.pderiv ii g))) = (0 : ℤ) := by
        have : (-1 : ℤ_[p]).valuation = 0 := Padic.valuation_units (-1 : ℤ_[p]ˣ)
        have : ((unitPart (Units.mk0 a ha))).val.valuation = 0 :=
          Padic.valuation_units (unitPart (Units.mk0 a ha))
        have : ((unitPart (Units.mk0 b hb))).val.valuation = 0 :=
          Padic.valuation_units (unitPart (Units.mk0 b hb))
        have : (2 : ℤ_[p]).valuation = 0 := by
          have : (toZMod (2 : ℤ_[p])) ≠ 0 := by
            intro hc
            rw [← Nat.cast_two, map_natCast, ZMod.natCast_eq_zero_iff] at hc
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hc)
          exact val_helper2 this
        have : (v ii).valuation = 0 := by exact val_helper2 hv_ne
        have : (↑(unitPart (Units.mk0 a ha)) * (2 * v ii)) ≠ 0 := by
          rw [mul_ne_zero_iff]
          constructor
          · simp
          · have : (2 : ℤ_[p]) ≠ 0 := by exact Ne.symm (NeZero.ne' 2)
            rw [mul_ne_zero_iff_left this]
            exact (ne_of_apply_ne toZMod (by rwa [map_zero]))
        rcases ii with ii | ii | ii
        · simp only [pderiv, Fin.isValue, map_sub, Derivation.leibniz_pow, Nat.add_one_sub_one,
          pow_one, mkDerivation_X, smul_eq_mul, mul_zero, Derivation.leibniz, nsmul_eq_mul,
          Nat.cast_ofNat, derivation_C, add_zero, aeval_eq_eval, map_mul, eval_C, eval_ofNat,
          eval_X, Int.natCast_eq_zero, g]
          simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same, map_one, mul_one, ne_eq,
            one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne, map_zero, mul_zero, sub_zero,
            Fin.reduceEq]
          rw [PadicInt.valuation_mul (by aesop) (by aesop)]
          grind
        · simp only [pderiv, Fin.isValue, map_sub, Derivation.leibniz_pow, Nat.add_one_sub_one,
          pow_one, mkDerivation_X, smul_eq_mul, mul_zero, Derivation.leibniz,
          nsmul_eq_mul, Nat.cast_ofNat, derivation_C, add_zero, aeval_eq_eval, map_mul, eval_C,
          eval_ofNat, eval_X, Int.natCast_eq_zero, g]
          simp only [Fin.isValue, zero_add, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true,
            Pi.single_eq_of_ne, map_zero, mul_zero, Pi.single_eq_same, map_one, mul_one, zero_sub,
            Fin.reduceEq, sub_zero]
          simp_rw [neg_eq_neg_one_mul (↑(unitPart (Units.mk0 a ha)) * (2 * v 1))]
          rw [PadicInt.valuation_mul (by aesop) (by aesop)]
          rw [PadicInt.valuation_mul (by aesop) (by aesop)]
          rw [PadicInt.valuation_mul (by aesop) (by aesop)]
          grind
        · simp only [aeval_eq_eval, Int.natCast_eq_zero, pderiv, Fin.isValue, map_sub,
          Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, mkDerivation_X, smul_eq_mul,
          mul_zero, Derivation.leibniz, nsmul_eq_mul, Nat.cast_ofNat, derivation_C, add_zero, g,
          Fin.isValue, Pi.single, Fin.isValue, ne_eq, Fin.zero_eq_mk, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, and_self, not_false_eq_true, Function.update_of_ne, Pi.zero_apply,
          mul_zero, Fin.one_eq_mk, Nat.add_eq_right, sub_self, zero_sub]
          simp only [Fin.isValue, map_neg, map_mul, eval_C, eval_ofNat, eval_X]
          simp only [Function.update]
          split_ifs with h
          · simp only [Fin.isValue, eq_rec_constant, map_one, mul_one]
            simp_rw [neg_eq_neg_one_mul (↑(unitPart (Units.mk0 b hb)) * (2 * v 2))]
            rw [PadicInt.valuation_mul (by aesop) (by aesop)]
            rw [PadicInt.valuation_mul (by aesop) (by aesop)]
            rw [PadicInt.valuation_mul (by aesop) (by aesop)]
            grind
          · simp
      have h₉ : ∃ (q: Fin 3 → ℤ_[p]), (MvPolynomial.aeval q g = 0) ∧ ∀ i, (1 : ℤ)-(0 : ℤ) ≤
        valuation (q i - v i) := by exact multivariable_hensel (n := 1) (k := 0) hk h₇ h₈
      obtain ⟨q, h₁₀, h₁₁⟩ := h₉
      let x : Fin 3 → ℚ_[p] := fun i => ((q i) : ℚ_[p])
      have : x ≠ 0 ∧ MvPolynomial.aeval x gQ = 0 := by
        constructor
        · unfold x
          have hq_ne : ((q ii) : ℚ_[p]) ≠ 0 := by
            have hvq_eq : toZMod (q ii) = toZMod (v ii) := by
              simp only [sub_zero] at h₁₁
              specialize h₁₁ ii
              norm_cast at h₁₁
              apply val_helper h₁₁
            have : (q ii) ≠ 0 := by
              rw [← hvq_eq] at hv_ne
              exact (ne_of_apply_ne toZMod (by rwa [map_zero]))
            rw [coe_ne_zero]
            exact this
          exact Ne.symm (mt (congrArg fun a ↦ a ii) (id (Ne.symm hq_ne)))
        · unfold gQ
          rw [aeval_map_algebraMap]
          exact (aeval_algebraMap_eq_zero_iff ℚ_[p] q g).mpr h₁₀
      exact ⟨x, this⟩
  obtain ⟨z, hz_ne, hz_ev⟩ := hx
  rw [hgQ] at hz_ev
  exact ⟨z, hz_ne, hz_ev⟩

--Note: this is very similiar to ```isSquare_of_zmod``` in the Lemmas file but I need the hypothesis
--to be ```IsSquare ((residue ℤ_[p]) m)``` instead of ```IsSquare m.toZMod```. I think this is the
--version of the lemma that we want since it matches the generalized definition of the Legendre
--symbol that we added to Mathlib.
include hp2 in
private lemma isSquare_of_zmod_residue {m : ℤ_[p]} (hm : ¬ (p : ℤ_[p]) ∣ m)
    (hmod : IsSquare ((residue ℤ_[p]) m)) : IsSquare m := by
  obtain ⟨n, hn⟩ := hmod
  have hn' := congr_arg (residueField (p := p)) hn
  simp only [map_mul] at hn'
  exact isSquare_of_zmod hp2 hm ⟨residueField (p := p) n, hn'⟩

--Note: Something weird is going on with hp2 here! It doesn't see the hypothesis ```hp2``` that is
--outside of the lemma.
/-- Main theorem for odd p, case v(a)=1, v(b)=0. -/
lemma odd_padic_unitPart_mul_p_unitPart (hp2 : p ≠ 2) :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p]) * p) ((unitPart (Units.mk0 b hb))) =
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by
        have hp0 : p ≠ 0 := by (expose_names; exact Ne.symm (NeZero.ne' ↑p))
        exact Nat.cast_ne_zero.mpr hp0
  have : hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p]) * p) ((unitPart (Units.mk0 b hb))) =
      hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p])) ((unitPart (Units.mk0 b hb))) *
      hilbertSym (p : ℚ_[p]) (unitPart (Units.mk0 b hb) : ℚ_[p]) := by
    refine left_mul_eq_of_eq_one ?_
    refine odd_padic_unitPart_unitPart hp2 ha hb
  rw [this, odd_padic_unitPart_unitPart hp2 ha hb, Int.one_mul]
  by_cases h₁ : legendreSym ((unitPart (Units.mk0 b hb)) : ℤ_[p]) = 1
  · have h_sq : IsSquare ((unitPart (Units.mk0 b hb)) : ℤ_[p]ˣ) := by
      have : IsSquare ((unitPart (Units.mk0 b hb)) : ℤ_[p]) := by
        rw [IsLocalRing.legendreSym.eq_one_iff] at h₁
        · refine isSquare_of_zmod_residue hp2 ?_ h₁
          refine Irreducible.not_dvd_unit (unitPart (Units.mk0 b hb)) ?_
          exact irreducible_p
        · exact Units.isUnit (unitPart (Units.mk0 b hb))
      exact Units.isSquare_coe_iff.mp this
    have : hilbertSym (p : ℚ_[p]) (unitPart (Units.mk0 b hb) : ℚ_[p]) = 1 := by
      obtain ⟨c, hc⟩ := h_sq
      rw [hc]
      simp only [Units.val_mul, PadicInt.coe_mul]
      rw [← pow_two]
      have : ((c : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        have : (c : ℤ_[p]) ≠ (0 : ℤ_[p]) := by
          (expose_names; exact Ne.symm (NeZero.ne' (c : ℤ_[p])))
        exact coe_ne_zero.mpr this
      (expose_names; exact eq_one_of_right_square hp_ne this)
    exact Nat.ToInt.of_eq (id (Eq.symm this)) (id (Eq.symm h₁)) rfl
  · have h₂ : legendreSym ((unitPart (Units.mk0 b hb)) : ℤ_[p]) = -1 := by
      refine (IsLocalRing.legendreSym.eq_neg_one_iff_not_one ?_).mpr h₁
      exact Units.isUnit (unitPart (Units.mk0 b hb))
    have : hilbertSym (p : ℚ_[p]) (unitPart (Units.mk0 b hb) : ℚ_[p]) = -1 := by
      contrapose h₂
      change _ ≠ _ at h₂
      have : ↑↑(unitPart (Units.mk0 b hb)) ≠ (0 : ℚ_[p]) := by
        refine coe_ne_zero.mpr ?_
        simp only [ne_eq, Units.ne_zero, not_false_eq_true]
      rw [← eq_one_iff_ne_neg_one hp_ne this] at h₂
      have : legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p]) = 1 := by
        refine (IsLocalRing.legendreSym.eq_one_iff ?_).mpr ?_
        · exact Units.isUnit (unitPart (Units.mk0 b hb))
        · refine IsSquare.map (residue ℤ_[p]) ?_
          refine Units.isSquare_coe_iff.mpr ?_
          rw [eq_one_iff_exists_solution ?_ (by simp)] at h₂
          · have this : ∃ z x y : ℤ_[p], IsUnit y ∧ z ^ 2 - ↑p * x ^ 2
              - ↑↑(unitPart (Units.mk0 b hb)) * y ^ 2 = 0 := by
              obtain ⟨z, x, y, h₂_ne, h₂_sol⟩ := h₂
              have : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by grind only
              have : (∃ r s : ℤ_[p]ˣ, ∃ t : ℤ_[p], (r : ℤ_[p]) ^ 2 - (p : ℤ_[p]) * t ^ 2
                - ↑↑(unitPart (Units.mk0 b hb)) * (s : ℤ_[p]) ^ 2  = (0 : ℤ_[p])) := by
                refine exists_nontrivial_units_zero this h₂_sol
              obtain ⟨r, s, t, hr⟩ := this
              set z := (r : ℤ_[p])
              set x := t
              set y := (s : ℤ_[p])
              have : IsUnit (y : ℤ_[p]) := by exact Units.isUnit s
              exact ⟨z, x, y, this, hr⟩
            obtain ⟨z, x, y, hy_unit, hz_eq⟩ := this
            have : ∃ w u v : ℤ_[p], (IsUnit v) ∧ (toZMod w) ^ 2 -
              toZMod (↑↑(unitPart (Units.mk0 b hb))) * (toZMod v) ^ 2 = 0 := by
              have h_mod := congr_arg toZMod hz_eq
              simp only [map_sub, map_mul, map_pow, map_zero, map_natCast, CharP.cast_eq_zero,
                zero_mul, sub_zero] at h_mod
              have hy_unit : IsUnit y := by
                exact (IsUnit.mem_submonoid_iff y).mp hy_unit
              exact ⟨z, x, y, hy_unit, h_mod⟩
            obtain ⟨z, x, y, hy_unit, hthis⟩ := this
            have : toZMod (↑↑(unitPart (Units.mk0 b hb))) =
              ((toZMod z) * (toZMod (y))⁻¹) ^ 2 := by
              refine (ZMod.inv_mul_eq_one_of_isUnit ?_ ((toZMod z * (toZMod y)⁻¹) ^ 2)).mp ?_
              · refine RingHom.isUnit_map toZMod ?_
                exact Units.isUnit (unitPart (Units.mk0 b hb))
              · have hy : toZMod y ≠ 0 := by
                  have : IsUnit y := by
                    exact (IsUnit.mem_submonoid_iff y).mp hy_unit
                  exact (this.map PadicInt.toZMod).ne_zero
                rw [sub_eq_zero] at hthis
                refine (ZMod.inv_mul_eq_one_of_isUnit ?_ ((toZMod z * (toZMod y)⁻¹) ^ 2)).mpr ?_
                · refine RingHom.isUnit_map toZMod ?_
                  exact Units.isUnit (unitPart (Units.mk0 b hb))
                · grind
            set r :=  (toZMod z) * (toZMod (y))⁻¹
            have h_sqr : IsSquare (↑(unitPart (Units.mk0 b hb)) : ℤ_[p]).toZMod := by
              rw [this]
              exact IsSquare.sq r
            have : IsSquare ((↑(unitPart (Units.mk0 b hb)) : ℤ_[p])) := by
              refine isSquare_of_zmod hp2 ?_ h_sqr
              refine Irreducible.not_dvd_unit (unitPart (Units.mk0 b hb)) ?_
              exact irreducible_p
            exact Units.isSquare_coe_iff.mp this
          · exact Nat.cast_ne_zero.mpr fun a ↦ hp_ne (congrArg Nat.cast a)
      refine (Int.isUnit_ne_iff_eq_neg ?_ ?_).mpr this
      · exact Associates.mk_eq_one.mp (congrArg Associates.mk this)
      · exact isUnit_neg_one
    grind

private lemma epsilon_helper : (Int.negOnePow (epsilon (p2 hp2))) = (legendreSym (-1 : ℤ_[p]) : ℤ)
  := by
    have hp_odd : p % 2 = 1 := by apply Nat.odd_iff.mp (hp.out.odd_of_ne_two hp2)
    have hp_fin : Fintype.card (ResidueField ℤ_[p]) = p := by
      rw [Fintype.card_congr (PadicInt.residueField (p := p)).toEquiv, ZMod.card]
    have hp_unit: IsUnit (p : ℤ_[2]) := by
          rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
          exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd)
    have h_eq : hp_unit.unit = p2 hp2 := by
          ext
          simp [p2]
    have hz : (legendreSym (-1 : ℤ_[p]) : ℤ) = _root_.legendreSym p (-1):= by
      rw [← Int.cast_one, ← Int.cast_neg]
      exact legendreSym.intCast hp_fin (-1)
    rw [hz]
    by_cases h₁ : _root_.legendreSym p (-1) = 1
    · rw [h₁]
      rw [legendreSym.eq_one_iff] at h₁
      · rw [Units.val_eq_one]
        (expose_names; rw [Int.cast_neg] at h₁)
        (expose_names; rw [Int.cast_one] at h₁)
        rw [ZMod.exists_sq_eq_neg_one_iff] at h₁
        refine Int.negOnePow_even (epsilon (p2 hp2)) ?_
        unfold epsilon
        simp only [Nat.reducePow, RingHom.toMonoidHom_eq_coe]
        have hp_mod: p % 4 = 1 := by omega
        have : Units.map (PadicInt.toZModPow 2).toMonoidHom hp_unit.unit = 1 := by
          ext
          simp only [Nat.reducePow, RingHom.toMonoidHom_eq_coe, Units.coe_map, IsUnit.unit_spec,
            MonoidHom.coe_ofClass, map_natCast, Units.val_one]
          change (p : ZMod 4) = ((1 : ℕ) : ZMod 4)
          rw [ZMod.natCast_eq_natCast_iff']
          exact hp_mod
        rw [← this]
        simp only [Nat.reducePow, RingHom.toMonoidHom_eq_coe]
        rw [← h_eq]
        simp only [↓reduceIte, Even.zero]
      · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, ne_eq, neg_eq_zero, one_ne_zero,
        not_false_eq_true]
    · rw [← legendreSym.eq_neg_one_iff_not_one] at h₁
      · rw [h₁]
        rw [legendreSym.eq_neg_one_iff] at h₁
        (expose_names; rw [Int.cast_neg] at h₁)
        (expose_names; rw [Int.cast_one] at h₁)
        rw [ZMod.exists_sq_eq_neg_one_iff.not, not_ne_iff] at h₁
        rw [Units.val_eq_neg_one]
        refine (Int.negOnePow_eq_neg_one_iff (epsilon (p2 hp2))).mpr ?_
        unfold epsilon
        simp only [Nat.reducePow, RingHom.toMonoidHom_eq_coe]
        have hp_mod: p % 4 = 3 := by omega
        have : Units.map (PadicInt.toZModPow 2).toMonoidHom hp_unit.unit = (3 : ZMod 4) := by
          simp only [Nat.reducePow, RingHom.toMonoidHom_eq_coe, Units.coe_map, IsUnit.unit_spec,
            MonoidHom.coe_ofClass, map_natCast]
          change (p : ZMod 4) = ((3 : ℕ) : ZMod 4)
          rw [ZMod.natCast_eq_natCast_iff']
          exact hp_mod
        rw [Int.odd_iff]
        split_ifs with h₂
        · rw [← h_eq, Units.ext_iff] at h₂
          norm_num at this
          norm_num at h₂
          grind
        · norm_num
      · grind


/-- Main theorem for odd p, case v(a)=1, v(b)=1. -/
lemma odd_padic_unitPart_mul_p_unitPart_mul_p :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p]) * p) ((unitPart (Units.mk0 b hb)) * p) =
      Int.negOnePow (epsilon (p2 hp2)) * (legendreSym (unitPart (Units.mk0 a ha) : ℤ_[p])) *
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) := by
  have h₁ : (Int.negOnePow (epsilon (p2 hp2))) = (legendreSym (-1 : ℤ_[p]) : ℤ) := by
    exact epsilon_helper hp2
  rw [← right_neg_mul]
  have : (-((unitPart (Units.mk0 a ha) : ℚ_[p]) * (p : ℚ_[p]) * ((unitPart (Units.mk0 b hb) : ℚ_[p])
    * (p : ℚ_[p])))) = ((-((unitPart (Units.mk0 a ha) : ℚ_[p]))
    * (unitPart (Units.mk0 b hb)) * (p : ℚ_[p]) ^ 2)) := by grind
  rw [this, mul_right_square_eq]
  · simp only [neg_mul]
    have h₂: ((unitPart (Units.mk0 a ha) : ℚ_[p])) * (unitPart (Units.mk0 b hb)) =
    ↑↑(unitPart (Units.mk0 (a * b) (mul_ne_zero ha hb))) := by
      simp only [unitPart, PadicInt.mkUnits_eq, Units.val_mk0]
      rw [Padic.valuation_mul ha hb, neg_add, zpow_add₀ (Nat.cast_ne_zero.mpr (hp.out).ne_zero)]
      ring
    rw [h₂]
    have h₃ : -((unitPart (Units.mk0 (a * b) (mul_ne_zero ha hb))) : ℚ_[p]) =
      ↑↑(unitPart (Units.mk0 (-(a * b)) (neg_ne_zero.mpr (mul_ne_zero ha hb)))) := by
      have hval : (-(a * b)).valuation = (a * b).valuation := by
        rw [← neg_one_mul, Padic.valuation_mul (by norm_num) (mul_ne_zero ha hb)]
        have h1 : (-1 : ℚ_[p]).valuation = 0 := by
          have : ((-1 : ℚ_[p]) ^ 2).valuation = (1 : ℚ_[p]).valuation := by norm_num
          rw [Padic.valuation_pow, Padic.valuation_one] at this
          exact two_nsmul_eq_zero.mp this
        rw [h1, zero_add]
      simp only [unitPart, PadicInt.mkUnits_eq, Units.val_mk0, hval]
      ring
    rw [h₃, odd_padic_unitPart_mul_p_unitPart ha]
    · rw [h₁]
      have : -((unitPart (Units.mk0 (a * b) (mul_ne_zero ha hb))) : ℤ_[p]) =
        ↑(unitPart (Units.mk0 (-(a * b)) (neg_ne_zero.mpr (mul_ne_zero ha hb)))) := by
        ext
        rw [PadicInt.coe_neg]
        exact h₃
      rw [← this]
      have : ((unitPart (Units.mk0 a ha) : ℤ_[p])) * (unitPart (Units.mk0 b hb)) =
        ↑(unitPart (Units.mk0 (a * b) (mul_ne_zero ha hb))) := by
        dsimp [unitPart, mkUnits]
        ring_nf
        exact PadicInt.ext_iff.mpr h₂
      rw [← this]
      have : -((unitPart (Units.mk0 a ha) : ℤ_[p]) * (unitPart (Units.mk0 b hb))) =
        ((-1 : ℤ_[p]) * (unitPart (Units.mk0 a ha) : ℤ_[p]) * (unitPart (Units.mk0 b hb))) :=
        by grind only
      rw [this]
      simp only [map_mul]
    · exact hp2
  · rw [Nat.cast_ne_zero]
    exact Ne.symm (NeZero.ne' p)

/-- If p is an odd prime and a, b are nonzero in ℚ_[p], then the Hilbert symbol (a, b)ₚ equals
(-1) ^ v(a) * v(b) * ε(p)  times the product of the Legendre symbol of the unit part of a to v(b)
times the Legendre symbol of the unit part of b to v(a). -/
theorem odd_padic_eq :
    (hilbertSym a b : ℚ) =
      Int.negOnePow (valuation (a : ℚ_[p]) * valuation (b : ℚ_[p]) * epsilon (p2 hp2)) *
      (legendreSym (unitPart (Units.mk0 a ha) : ℤ_[p])) ^ (valuation (b : ℚ_[p])) *
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) ^ valuation (a : ℚ_[p]) := by
  sorry

end odd

section two

open Padic PadicInt

variable {a b : (ℚ_[2])} (ha : a ≠ 0) (hb : b ≠ 0)

private lemma four_times_unit (x : (ZMod (2 ^ 3))ˣ) : 4 * x.val = 4 := by
  decide +revert

private lemma eq_one_of_left_one_zmod_eight {x : ℤ_[2]ˣ} (y : ℤ_[2]ˣ)
    (h : (x : ℤ_[2]).toZModPow 3 = 1) : hilbertSym (x : ℚ_[2]) y = 1 := by
  have ⟨r, hr⟩ : IsSquare (x : ℤ_[2]) := by
    apply isSquare_of_zmodPow _ (by simp [h])
    simpa [zmodRepr_eq_zero_iff_dvd] using PadicInt.zmodRepr_units_ne_zero x
  rw [hr, ← pow_two, coe_pow, eq_one_of_left_square (by aesop) (by simp)]

private lemma eq_one_of_left_neg_three_zmod_eight {x : ℤ_[2]ˣ} (y : ℤ_[2]ˣ)
    (h : (x : ℤ_[2]).toZModPow 3 = -3) : hilbertSym (x : ℚ_[2]) y = 1 := by
  have ⟨r, hr⟩ : IsSquare (x + 4 * y : ℤ_[2]) := by
    apply isSquare_of_zmodPow
    · rw [dvd_add_left ⟨2 * y.val, by grind⟩, ← Nat.cast_two (R := ℤ_[2]),
        ← PadicInt.zmodRepr_eq_zero_iff_dvd]
      exact PadicInt.zmodRepr_units_ne_zero x
    rw [map_add, map_mul, show (toZModPow 3) y.val = Units.map (toZModPow 3).toMonoidHom y by rfl,
      map_ofNat (toZModPow 3) 4, four_times_unit, h]
    exact ⟨1, by ring⟩
  rw [eq_one_iff_exists_solution (by simp) (by simp)]
  refine ⟨r, 1, 2, by simp, ?_⟩
  norm_cast
  simp [pow_two, ← hr, show (4 : ℚ_[2]) = (4 : ℤ_[2]) by rfl, mul_comm (4 : ℤ_[2])]

private lemma eq_one_of_left_one_zmod_four (h : toZModPow 2 (unitPart (Units.mk0 a ha)).val = 1) :
    hilbertSym (unitPart (Units.mk0 a ha) : ℚ_[2]) (unitPart (Units.mk0 b hb)) = 1 := by
  let x := Units.map (toZModPow 3).toMonoidHom (unitPart (Units.mk0 a ha))
  have hx : x.val = 1 ∨ x.val = -3 := by
    by_contra h'
    have : ZMod.castHom (by simp) (R := ZMod (2 ^ 2)) x.val = 3 := by
      generalize x = y at *
      decide +revert
    have heq : x.val.castHom (by simp) (R := ZMod (2 ^ 2)) =
        (toZModPow 2) (unitPart (Units.mk0 a ha)) := by
      simp [x, ← PadicInt.zmod_cast_comp_toZModPow 2 3 (by norm_num)]
    simp only [← heq, this] at h
    tauto
  rcases hx with h1 | h1
  · exact eq_one_of_left_one_zmod_eight (unitPart (Units.mk0 b hb)) h1
  · exact eq_one_of_left_neg_three_zmod_eight (unitPart (Units.mk0 b hb)) h1

private lemma sum_squares_ne_zero (x y : ℤ_[2]) {z : ℤ_[2]} (hz : IsUnit z) :
    toZModPow 2 z ^ 2 + toZModPow 2 x ^ 2 + toZModPow 2 y ^ 2 ≠ 0 := by
  have hz' : toZModPow 2 z ^ 2 = 1 := by
    have := ZMod.units_four (Units.map (toZModPow 2).toMonoidHom hz.unit)
    simp [← Units.val_inj] at this
    aesop
  rw [hz']
  generalize toZModPow 2 x = x'
  generalize toZModPow 2 y = y'
  decide +revert

/-- Given `a`, `b` in `ℚ_[2]`, the Hilbert Symbol of the unit part of `a` and `b` is `-1` to the
power of `ε` of the unit part of `a` times `ε` of the unit part of `b`. -/
lemma twoadic_unitPart_unitPart :
    hilbertSym (unitPart (Units.mk0 a ha) : ℚ_[2]) (unitPart (Units.mk0 b hb)) =
    Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) * epsilon (unitPart (Units.mk0 b hb))) := by
  simp only [epsilon, Nat.reducePow, RingHom.toMonoidHom_eq_coe, ← Units.val_inj, Units.coe_map,
    MonoidHom.coe_ofClass, Units.val_one, mul_ite, mul_zero, mul_one]
  split_ifs with hb1 ha1
  · rw [comm]; simpa using eq_one_of_left_one_zmod_four hb ha hb1
  · simpa using eq_one_of_left_one_zmod_four ha hb ha1
  · simp only [hilbertSym, coe_eq_zero, Units.ne_zero, or_self, ↓reduceIte, ne_eq, Prod.mk.injEq,
      not_and, Int.reduceNeg, Int.negOnePow_one, Units.val_neg, Units.val_one, ite_eq_right_iff,
      reduceCtorEq, imp_false, not_exists]
    intro z x y _ hsol
    have ⟨z, y, x, hsol, hunit⟩ := exists_padicInt_sol (by tauto) hsol
    have hu {u : ℤ_[2]ˣ} (hu : ¬ toZModPow 2 u.val = 1) : (u : ℤ_[2]).toZModPow 2 = -1 := by
      rw [← MonoidHom.coe_ofClass, ← Units.coe_map] at hu ⊢
      generalize (Units.map (toZModPow 2).toMonoidHom) u = u' at *
      decide +revert
    have eq_mod4 := congr_arg (toZModPow 2) hsol
    simp only [Nat.reducePow, map_sub, map_pow, map_mul, hu ha1, neg_mul, one_mul, sub_neg_eq_add,
      hu hb1, map_zero] at eq_mod4
    rcases hunit with hz | hy | hx
    · exact sum_squares_ne_zero x y hz eq_mod4
    · apply sum_squares_ne_zero x z hy
      rw [← eq_mod4]
      ring
    · apply sum_squares_ne_zero y z hx
      rw [← eq_mod4]
      ring

/-- Given `a`, `b` in `ℚ_[2]`, the Hilbert Symbol of the unit part of `a` times `2`and `b` is `-1`
to the power of `ε` of the unit part of `a` times `ε` of the unit part of `b` plus `ω` of the
unit part of `b`. -/
lemma twoadic_unitPart_mul_two_unitPart :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * 2) ((unitPart (Units.mk0 b hb))) =
      Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) * epsilon (unitPart (Units.mk0 b hb)) +
      omega (unitPart (Units.mk0 b hb))) := by
  sorry

/-- Given `a`, `b` in `ℚ_[2]`, the Hilbert Symbol of the unit part of `a` times `2`and `b` times
`2` is `-1` to the power of `ε` of the unit part of `a` times `ε` of the unit part of `b` plus `ω`
of the unit part of `b` plus `ω` of the unit part of `a`. -/
lemma twoadic_unitPart_mul_two_unitPart_mul_two :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * 2) ((unitPart (Units.mk0 b hb)) * 2) =
      Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) * epsilon (unitPart (Units.mk0 b hb)) +
      omega (unitPart (Units.mk0 b hb)) + omega (unitPart (Units.mk0 a ha))) := by
  sorry

--reduce to (a, b) = (u_a * 2 ^ (v_2(a) mod 2), u_b * 2 ^ (v_2(b) mod 2))
private lemma twoadic_eq_uniPart_mul_two_pow_valuation_mod_two :
    hilbertSym a b =
      hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * (2 : ℚ_[2]) ^ (a.valuation % 2))
        ((unitPart (Units.mk0 b hb) : ℚ_[2]) * (2 : ℚ_[2]) ^ (b.valuation % 2)) := by
  have h : ∀ x : ℤ, ∃ s, s ≠ 0 ∧ (2 : ℚ_[2]) ^ x = 2 ^ (x % 2) * s ^ 2 := by
    refine fun x ↦ ⟨(2 : ℚ_[2]) ^ ((x - x % 2) / 2), zpow_ne_zero _ (by norm_num), ?_⟩
    nth_rw 1 [show x = x % 2 + 2 * ((x - x % 2) / 2) by omega, zpow_add₀ (by norm_num),
      show 2 * ((x - x % 2) / 2) = ((x - x % 2) / 2) * 2 by omega, zpow_mul, ← zpow_ofNat]
  obtain ⟨s1, h1₀, h1⟩ := h a.valuation
  obtain ⟨s2, h2₀, h2⟩ := h b.valuation
  nth_rw 1 [eq_unitPart_mul_p_pow_valuation ha, eq_unitPart_mul_p_pow_valuation hb]
  rw_mod_cast [h1, h2, ← mul_assoc, mul_left_square_eq h1₀, ← mul_assoc, mul_right_square_eq h2₀]

private lemma _root_.Int.negOnePow_eq_mod_two : Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) *
    epsilon (unitPart (Units.mk0 b hb)) + a.valuation * omega (unitPart (Units.mk0 b hb)) +
    b.valuation * omega (unitPart (Units.mk0 a ha))) =
      Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) *
      epsilon (unitPart (Units.mk0 b hb)) + a.valuation % 2 * omega (unitPart (Units.mk0 b hb)) +
      b.valuation % 2 * omega (unitPart (Units.mk0 a ha))) := by
  grind [Int.negOnePow_eq_iff]

/-- If `a`, `b` are nonzero in `ℚ_[2]`, then the Hilbert symbol `(a, b)₂` equals
`(-1) ^ (ε(u_a)ε(u_b) + v(a)ω(u_b) + v(b)ω(u_a))`, where `u_a`, `u_b` are the unit parts of `a`,
`b`. -/
theorem twoadic_eq :
    hilbertSym a b = Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) *
      epsilon (unitPart (Units.mk0 b hb)) + valuation (a : ℚ_[2]) *
      omega (unitPart (Units.mk0 b hb)) + valuation (b : ℚ_[2]) *
      omega (unitPart (Units.mk0 a ha))) := by
  rw [twoadic_eq_uniPart_mul_two_pow_valuation_mod_two ha hb, Int.negOnePow_eq_mod_two ha hb]
  by_cases ha' : a.valuation % 2 = 0
  · by_cases hb' : b.valuation % 2 = 0
    · simp [ha', hb', twoadic_unitPart_unitPart ha hb]
    · rw [comm]
      simp [ha', Int.emod_two_ne_zero.mp hb', omega, epsilon, twoadic_unitPart_mul_two_unitPart]
      grind
  · by_cases hb' : b.valuation % 2 = 0
    · simp [Int.emod_two_ne_zero.mp ha', hb', omega, twoadic_unitPart_mul_two_unitPart]
    · simp [Int.emod_two_ne_zero.mp ha', Int.emod_two_ne_zero.mp hb', omega,
        twoadic_unitPart_mul_two_unitPart_mul_two]

end two

instance _root_.Padic.instHasBilinHilbertSym : HasBilinHilbertSym ℚ_[p] where
  mul_left_eq {a a' b} := by
    sorry

end Padic

/-
# Global properties of the Hilbert symbol
-/
open Filter Int Nat

/-- The instance that provides the fact that an element of type Nat.Primes is prime. -/
scoped instance fact_prime (p : Nat.Primes) : Fact (Nat.Prime p) := fact_iff.mpr p.property

/-- A property that a rational number is either equal to -1 or a natural prime. -/
abbrev IsNegOneOrPrime (a : ℚ) : Prop := a = -1 ∨ ∃ r : ℕ, r.Prime ∧ (a : ℚ) = r

/-- `x ≠ 0' in `ℚ_[p]' when `x' is `-1' or a prime -/
lemma IsNegOneOrPrime.valuation_ne_zero {p : ℕ} [Fact (Nat.Prime p)] {x : ℚ}
    (hx : IsNegOneOrPrime x) : (x : ℚ_[p]) ≠ 0 := by rcases hx <;> aesop

/-- the actual Hilbert symbol computation, once both valuations vanish. -/
lemma eq_one_of_valuation_zero {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {a b : ℚ} (ha : (a : ℚ_[p]) ≠ 0) (hb : (b : ℚ_[p]) ≠ 0)
    (hva : (a : ℚ_[p]).valuation = 0) (hvb : (b : ℚ_[p]).valuation = 0) :
    hilbertSym (a : ℚ_[p]) b = 1 := by
  simp [← Rat.intCast_eq_one_iff, odd_padic_eq hp2 ha hb, hva, hvb]

/-- The Hilbert symbol of (numerator of a)*(denominator of a) and b is that of a and b. -/
theorem num_mul_den_left {K : Type*} [Field K] [CharZero K] (a : ℚ) (b : K) :
    hilbertSym ((a.num * a.den : ℤ) : K) b = hilbertSym (a : K) b := by
  set N := (a : ℚ).num with hN
  set D := (a : ℚ).den with hD
  calc
    _ = hilbertSym ((((N / D) * D ^ 2) : ℚ) : K) b := by
      congr 1; push_cast; field_simp
    _ = hilbertSym (((N / D) : ℚ) : K) b := by
      simpa using mul_square_eq (b := (b : K)) (a' := D)
        (cast_ne_zero.mpr (a : ℚ).den_ne_zero) one_ne_zero
    _ = hilbertSym (a : K) b := by rw [← Rat.num_div_den a]

theorem num_mul_den_right {K : Type*} [Field K] [CharZero K] (a : K) (b : ℚ) :
    hilbertSym (a : K) ((b.num * b.den : ℤ) : K) = hilbertSym (a : K) b := by
  rw [comm, num_mul_den_left, comm]

/-- Let a and b be rational units. Suppose given d either -1 or prime, the Hilbert symbol of a and d
is 1 for all but finitely many primes. Then, for all but finitely many primes, the Hilbert symbol
of a and (numerator of b)*(denominator of b) is 1. -/
theorem sign_mul_num_den {a : ℚˣ} (ha : ∀ (d : ℚˣ) (_ : IsNegOneOrPrime d),
      ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) d = 1) (b : ℚˣ) :
    ∀ᶠ (q : Primes) in cofinite, hilbertSym (a : ℚ_[q]) (sign (b.val.num * b.val.den) : ℚ) = 1 := by
  rcases sign_trichotomy (b.val.num * b.val.den) with h1 | h0 | hneg1
  · simp only [h1, Int.cast_one, Rat.cast_one]
    exact Eventually.of_forall (fun q ↦ one_right (by simp))
  · exact absurd (sign_eq_zero_iff_zero.mp h0) (by simp [(b : ℚ).den_ne_zero])
  · simpa [hneg1] using ha (-1) (Or.inl rfl)

/-- Let a be a rational unit and b ∈ ℕ be nonzero. Suppose given d either -1 or prime,
the Hilbert symbol of a and d is 1 for all but finitely many primes. Then, for all but finitely
many primes, the Hilbert symbol of a and b is 1. -/
theorem natCast {a : ℚˣ} (ha : ∀ (d : ℚˣ) (_ : IsNegOneOrPrime d),
      ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) d = 1) {b : ℕ} (hb : b ≠ 0) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) b = 1 := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => tauto
  | h₂ x hx =>
    obtain rfl : x = 1 := Nat.isUnit_iff.mp hx
    exact Eventually.of_forall (fun q ↦ one_right (by simp [a.ne_zero]))
  | h₃ m p' hm1 hp' hm2 =>
    have hBase : ∀ᶠ q : Primes in cofinite, hilbertSym (a : ℚ_[q]) p' = 1 :=
      ha (Units.mk0 (p' : ℚ) (by exact_mod_cast hp'.ne_zero))
        (Or.inr ⟨p', prime_iff.mpr hp', by simp⟩)
    filter_upwards [eventually_and.mpr ⟨hm2 hm1, hBase⟩] with q ⟨hq1, hq2⟩
    simp [right_mul_eq_of_eq_one hq2, hq1]

namespace eventually_one

/-- For all but finitely many primes, the Hilbert symbol of -1 and -1 is 1. -/
theorem of_neg_one_of_neg_one :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym ((-1 : ℚ) : ℚ_[p]) ((-1 : ℚ)) = 1 := by
  apply (Set.finite_singleton ⟨2, prime_two⟩).subset
  intro ⟨p, hp⟩ hne
  by_contra hcon
  have hp2 : p ≠ 2 := by contrapose hcon; aesop
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  exact hne (eq_one_of_valuation_zero hp2
    (IsNegOneOrPrime.valuation_ne_zero (Or.inl rfl))
    (IsNegOneOrPrime.valuation_ne_zero (Or.inl rfl))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inl rfl))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inl rfl)))

/-- Fix b a prime. For all but finitely many primes, the Hilbert symbol of -1 and b is 1. -/
theorem of_neg_one_of_prime {b : ℕ} (hb : Nat.Prime b) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym ((-1 : ℚ) : ℚ_[p]) (b : ℚ) = 1 := by
  refine (Set.toFinite ({⟨2, prime_two⟩, ⟨b, hb⟩} : Set Primes)).subset ?_
  intro ⟨p, hp⟩ hne
  by_contra hcon
  have hpr : p ≠ b := fun h ↦ hcon (by subst h; tauto)
  have hp2 : p ≠ 2 := by
    intro h2
    exact hcon (Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h2)))
  have hfact : Fact (Nat.Prime p) := ⟨hp⟩
  exact hne (eq_one_of_valuation_zero hp2
    (IsNegOneOrPrime.valuation_ne_zero (Or.inl rfl))
    (IsNegOneOrPrime.valuation_ne_zero (Or.inr ⟨b, hb, rfl⟩))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inl rfl))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inr ⟨b, hb, rfl, hpr⟩)))

/-- Given primes a and b, for all but finitely many primes, the Hilbert symbol of a and b is 1. -/
theorem of_prime_of_prime {a b : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym ((a : ℚ) : ℚ_[p]) (b : ℚ) = 1 := by
  refine (Set.toFinite ({⟨2, prime_two⟩, ⟨a, ha⟩, ⟨b, hb⟩} : Set Primes)).subset ?_
  intro ⟨p, hp⟩ hne
  by_contra hcon
  have : Fact (Nat.Prime p) := ⟨hp⟩
  exact hne (eq_one_of_valuation_zero
    (fun h2 ↦ hcon (Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h2))))
    (IsNegOneOrPrime.valuation_ne_zero (Or.inr ⟨a, ha, rfl⟩))
    (IsNegOneOrPrime.valuation_ne_zero (Or.inr ⟨b, hb, rfl⟩))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inr ⟨a, ha, rfl, by grind⟩))
    (Padic.valuation_eq_zero_of_neg_one_or_prime (Or.inr ⟨b, hb, rfl, by grind⟩)))

/-- Suppose a and b are each either -1 or prime. Then for all but finitely many primes,
the Hilbert symbol of a and b is 1. -/
theorem of_IsNegOneOrPrime {a b : ℚˣ} (ha : IsNegOneOrPrime a) (hb : IsNegOneOrPrime b) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) b = 1 := by
  rcases ha with ha | ⟨r, hr, ha⟩ <;> rcases hb with hb | ⟨q, hq, hb⟩
  · simpa [ha, hb] using of_neg_one_of_neg_one
  · simpa [ha, hb] using of_neg_one_of_prime hq
  · simpa [ha, hb, comm] using of_neg_one_of_prime hr
  · simpa [ha, hb] using of_prime_of_prime hr hq

/-- Let a and b be rational units. Suppose given d either -1 or prime,
the Hilbert symbol of a and d is 1 for all but finitely many primes. Then, for all but finitely
many primes, the Hilbert symbol of b and a is 1. -/
theorem almost_all_one_left {a : ℚˣ} (ha : ∀ (d : ℚˣ) (_ : IsNegOneOrPrime d),
      ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) d = 1) (b : ℚˣ) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) (b : ℚ_[p]) = 1 := by
  set N := (b : ℚ).num
  set D := (b : ℚ).den
  have h_nat : ∀ᶠ p : Primes in cofinite, hilbertSym (a : ℚ_[p]) ((N * D).natAbs : ℚ) = 1 :=
    natCast ha (natAbs_ne_zero.mpr (mul_ne_zero (Rat.num_ne_zero.mpr b.ne_zero)
      (ofNat_ne_zero.mpr (b : ℚ).den_ne_zero)))
  filter_upwards [sign_mul_num_den ha b, h_nat] with p hsignND hnatND
  have hsplitQ : ((N * D : ℤ) : ℚ) = ((sign (N * D) : ℤ) : ℚ) * ((N * D).natAbs : ℚ) := by
    rw [← cast_natCast (R := ℚ), ← Int.cast_mul, sign_mul_natAbs]
  rw [← num_mul_den_right, ← Rat.cast_intCast, hsplitQ, Rat.cast_mul,
    right_mul_eq_of_eq_one hsignND, hnatND]

end eventually_one

open eventually_one in
/-- For all but finitely many primes `p`, the Hilbert symbol of `a` and `b` at `p` is `1`. -/
theorem almost_all_one (a b : ℚˣ) :
    ∀ᶠ (p : Primes) in cofinite, hilbertSym (a : ℚ_[p]) b = 1 := by
  suffices hreduction : ∀ (c d : ℚˣ) (hc : IsNegOneOrPrime c) (hd : IsNegOneOrPrime d),
      (∀ᶠ (p : Primes) in cofinite, hilbertSym (c : ℚ_[p]) d = 1) by
    have one_reduced_general {c₀ : ℚˣ}
        (hc : ∀ (d : ℚˣ) (_ : IsNegOneOrPrime d), ∀ᶠ p : Primes in cofinite,
          hilbertSym (c₀ : ℚ_[p]) d = 1) (b' : ℚˣ) :
        ∀ᶠ p : Primes in cofinite, hilbertSym (b' : ℚ_[p]) c₀ = 1 := by
      filter_upwards [almost_all_one_left hc b'] with p hp
      rw [comm, hp]
    have hbase_b (d : ℚˣ) (hd : IsNegOneOrPrime d) :
        ∀ᶠ p : Primes in cofinite, hilbertSym (b : ℚ_[p]) d = 1 := by
      filter_upwards [almost_all_one_left (fun _ he ↦ hreduction _ _ hd he) b] with p hp
      rw [comm, hp]
    exact one_reduced_general hbase_b a
  · apply of_IsNegOneOrPrime

/-- The product of the Hilbert symbols at all places equals 1. -/
theorem prod_eq_one (a b : ℚˣ) :
    hilbertSym (a : ℝ) b * (∏ᶠ (p : Primes), hilbertSym (a : ℚ_[p]) b) = 1 := by
  sorry

end hilbertSym
