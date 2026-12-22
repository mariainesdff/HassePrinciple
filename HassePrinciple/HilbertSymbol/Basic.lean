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

/-- Main theorem for odd p, case v(a)=0, v(b)=0. -/
lemma odd_padic_unitPart_unitPart :
    hilbertSym (unitPart (Units.mk0 a ha) : ℚ_[p]) (unitPart (Units.mk0 b hb)) = 1 := by
  sorry

/-- Main theorem for odd p, case v(a)=1, v(b)=0. -/
lemma odd_padic_unitPart_mul_p_unitPart :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p]) * p) ((unitPart (Units.mk0 b hb))) =
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) := by
  sorry

/-- Main theorem for odd p, case v(a)=1, v(b)=1. -/
lemma odd_padic_unitPart_mul_p_unitPart_mul_p :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[p]) * p) ((unitPart (Units.mk0 b hb)) * p) =
      Int.negOnePow (epsilon (p2 hp2)) * (legendreSym (unitPart (Units.mk0 a ha) : ℤ_[p])) *
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) := by
  sorry

/-- If p is an odd prime and a, b are nonzero in ℚ_[p], then the Hilbert symbol (a, b)ₚ equals
(-1) ^ v(a) * v(b) * ε(p)  times the product of the Legendre symbol of the unit part of a to v(b)
times the Legendre symbol of the unit part of b to v(a). -/
theorem odd_padic_eq :
    (hilbertSym a b : ℚ) =
      Int.negOnePow (valuation (a : ℚ_[p]) * valuation (b : ℚ_[p]) * epsilon (p2 hp2)) *
      (legendreSym (unitPart (Units.mk0 a ha) : ℤ_[p])) ^ (valuation (b : ℚ_[p])) *
      (legendreSym (unitPart (Units.mk0 b hb) : ℤ_[p])) ^ valuation (a : ℚ_[p]):= by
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

open MvPolynomial in
private lemma twoadic_two_unitPart :
    hilbertSym (2 : ℚ_[2]) ((unitPart (Units.mk0 b hb))) =
      Int.negOnePow (omega (unitPart (Units.mk0 b hb))) := by
  simp only [omega]
  split_ifs with h
  · rcases h with h | h
    · have h' : (toZModPow 3) (unitPart (Units.mk0 b hb)).val =
        Units.map (toZModPow 3).toMonoidHom (unitPart (Units.mk0 b hb)) := rfl
      simp only [h, Nat.reducePow, Units.val_one] at h'
      have hsq : IsSquare ((toZModPow 3) (unitPart (Units.mk0 b hb)).val) := ⟨1, by grind⟩
      have nedvd : ¬ (2 ∣ (unitPart (Units.mk0 b hb)).val) :=
        Irreducible.not_dvd_unit _ PadicInt.irreducible_p
      have ⟨k, hk⟩ := PadicInt.isSquare_of_zmodPow nedvd hsq
      rw [hk, ← pow_two, coe_pow, eq_one_of_right_square (by aesop) (by aesop), Int.negOnePow_zero,
        Units.val_one]
    --multivar hensel
    simp only [Int.negOnePow_zero, Units.val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      coe_eq_zero, Units.ne_zero, eq_one_iff_exists_solution, Prod.mk.injEq, not_and]
    set v := unitPart (Units.mk0 b hb)
    set f : MvPolynomial (Fin 3) ℤ_[2] := X 2 ^ 2 - 2 * X 0 ^ 2 - C v.val * X 1 ^ 2
    set a : Fin 3 → ℤ_[2] := fun _ ↦ (1 : ℤ_[2])
    have hF : ‖(aeval a) f‖ ≤ 2 ^ (-3 : ℤ) := by
      simp only [Fin.isValue, aeval_eq_eval, map_sub, map_pow, eval_X, one_pow, map_mul, eval_ofNat,
        mul_one, eval_C, Int.reduceNeg, zpow_neg, zpow_ofNat, a, f]
      ring_nf
      have : (toZModPow 3) v.val = -1 := by
        rw [show (toZModPow 3) v.val = Units.map (toZModPow 3).toMonoidHom v by rfl, h]
        simp
      have ⟨x, hx⟩ : 8 ∣ 1 + v.val := by
        rw [show 8 = ((2 : ℕ) : ℤ_[2]) ^ 3 by ring, PadicInt.pow_p_dvd_iff_toZModPow_eq_zero]
        simp [this]
      rw [show -1 - v.val = - (1 + v.val) by ring, norm_neg, hx]
      simp only [norm_mul, one_div, ge_iff_le]
      have : ‖x‖ ≤ 1 := norm_le_one x
      have : ‖(8 : ℤ_[2])‖ = 8⁻¹ := by
        rw [show (8 : ℤ_[2]) = 2 ^ 3 by norm_num]
        simp only [norm_pow]
        rw [← Nat.cast_two (R := ℤ_[2]), PadicInt.norm_p]
        norm_num
      rw [← mul_one 8⁻¹]
      exact mul_le_mul (by aesop) (by aesop) (by aesop) (by aesop)
    have hJ : ‖(aeval a) (pderiv 2 f)‖ = 2 ^ (-1 : ℤ) := by
      simp only [aeval, Algebra.algebraMap_self, pderiv, Fin.isValue, map_sub,
        Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, mkDerivation_X, Pi.single_eq_same,
        smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat, Derivation.leibniz, ne_eq, Fin.reduceEq,
        not_false_eq_true, Pi.single_eq_of_ne, mul_zero, zero_add, derivation_C, add_zero, sub_zero,
        AlgHom.coe_mk, coe_eval₂Hom, eval₂_mul, eval₂_ofNat, eval₂_X, eval₂_pow, one_pow, eval₂_id,
        one_mul, Int.reduceNeg, zpow_neg, zpow_ofNat, a, f]
      ring_nf
      rw [show (2 : MvPolynomial (Fin 3) ℤ_[2]) = C 2 by rfl]
      simp only [Fin.isValue, derivation_C, map_zero, sub_zero, one_div]
      rw [← Nat.cast_two (R := ℤ_[2]), PadicInt.norm_p]
      norm_num
    have ⟨sol, eq, cond⟩ :=
      multivariable_hensel' (by norm_num : (0 : ℤ) ≤ 2 * 1 ∧ (2 : ℤ) * 1 < 3) hF hJ
    use sol 2, sol 0, sol 1
    constructor
    · simp only [Fin.isValue, coe_eq_zero]
      intro _ hx _
      specialize cond 0
      simp [a, hx] at cond
      linarith
    rw [← coe_eq_zero] at eq
    simp only [Fin.isValue, ← eq, aeval_eq_eval, map_sub, map_pow, eval_X, map_mul, eval_ofNat,
      eval_C, PadicInt.coe_sub, coe_pow, PadicInt.coe_mul, sub_left_inj, sub_right_inj,
      mul_eq_mul_right_iff, f]
    exact Or.inl rfl
  revert h
  contrapose!
  intro h
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.reduceNeg] at h
  rw [← eq_one_iff_ne_neg_one (by aesop) (by aesop),
    eq_one_iff_exists_solution (by aesop) (by aesop)] at h
  obtain ⟨z, x, y, hnonzero, heq⟩ := h
  have ⟨z, y, x, hsol⟩ := exists_nontrivial_units_zero (by grind : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) heq
  have eq_mod8 := congr_arg (toZModPow 3) hsol
  have h' (u : ℤ_[2]ˣ) : toZModPow 3 u.val ^ 2 = 1 := by
    have := ZMod.units_eight (Units.map (toZModPow 3).toMonoidHom u)
    simp [← Units.val_inj] at this
    aesop
  simp only [Nat.reducePow, Nat.cast_ofNat, map_sub, map_pow, h', map_mul, mul_one,
    map_zero] at eq_mod8
  rw [sub_eq_zero] at eq_mod8
  symm at eq_mod8
  have squares : ∀ x' : ZMod (2 ^ 3), x' ^ 2 = 0 ∨ x' ^ 2 = 1 ∨ x' ^ 2 = 4 := by decide
  rcases squares ((toZModPow 3) x) with hs | hs | hs
  all_goals
    simp [map_ofNat (toZModPow 3), hs] at eq_mod8
    aesop

--Is it worth keeping it? It's a corollary of Hensel's application PadicInt.isSquare_of_zmodPow
private lemma _root_.ZMod.squares_eight {u : ℤ_[2]ˣ} : (toZModPow 3) u.val = (1 : ℤ) ↔
    ∃ s : ℤ_[2]ˣ, u.val = s ^ 2 := by
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ => ?_⟩
  · have hmod : IsSquare ((toZModPow 3) u.val) := ⟨1, by simp [h]⟩
    have hnot : ¬ (2 : ℤ_[2]) ∣ u.val := Irreducible.not_dvd_unit u PadicInt.irreducible_p
    obtain ⟨s, hs⟩ := PadicInt.isSquare_of_zmodPow hnot hmod
    have hs_unit : IsUnit s :=
      (isUnit_pow_iff (n := 2) (by norm_num)).mp (by simp [pow_two, ← hs])
    exact ⟨hs_unit.unit, by simpa [pow_two, hs_unit.unit_spec] using hs⟩
  · have := ZMod.units_eight (Units.map (toZModPow 3).toMonoidHom s)
    simp [← Units.val_inj] at this
    aesop

private lemma _root_.ZMod.eq_modsq {m : ℤ_[2]ˣ} {n : ℤ} (hn : IsUnit (n : ZMod (2 ^ 3))) :
    ((toZModPow 3) m.val = (n : ℤ) ↔ ∃ s : ℤ_[2]ˣ, m.val = n * s ^ 2) := by
  refine ⟨fun heq ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have n' : IsUnit (n : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff]
      have hunit : IsUnit ((n : ZMod 2)) := by
        simpa [ZMod.ringHom_map_cast] using IsUnit.map (ZMod.castHom (by norm_num) (R := ZMod 2)) hn
      refine le_antisymm (PadicInt.norm_le_one n) (not_lt.mp ?_)
      rw [PadicInt.norm_lt_one_iff_dvd, PadicInt.p_dvd_iff_toZMod_eq_zero]
      aesop
    set u := m * (n'.unit)⁻¹
    have hu : (toZModPow 3) u.val = (1 : ℤ) := by
      have : (toZModPow 3) ↑n'.unit⁻¹ = hn.unit⁻¹.val := by
        have : Units.map (toZModPow 3).toMonoidHom n'.unit = hn.unit := by ext; simp
        simp [← this]
      simp only [Nat.reducePow, Units.val_mul, map_mul, heq, Int.cast_one, u]
      rw [show n = hn.unit.val by exact hn.unit_spec, this, Units.mul_inv hn.unit]
    rw [ZMod.squares_eight] at hu
    obtain ⟨s, hs⟩ := hu
    have hm : m.val = n'.unit.val * u.val := by
      simp only [IsUnit.unit_spec, Units.val_mul, u]
      rw [← mul_assoc, mul_comm (n : ℤ_[2]) _, mul_assoc]
      change ↑m = ↑m * (n'.unit.val * ↑n'.unit⁻¹)
      aesop
    exact ⟨s, by rw [hm, n'.unit_spec, ← hs]⟩
  rw [hs]
  norm_num
  rw [show (toZModPow 3) s.val = Units.map (toZModPow 3).toMonoidHom s by rfl]
  generalize ((Units.map (toZModPow 3).toMonoidHom) s) = s'
  rcases ZMod.units_eight s' with hs' | hs' | hs' | hs'
  all_goals
    simp only [Nat.reducePow, hs', IsUnit.mul_eq_left hn]
    decide

private lemma twoadic_mul :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * 2) ((unitPart (Units.mk0 b hb))) =
      hilbertSym (2 : ℚ_[2]) ((unitPart (Units.mk0 b hb))) *
        hilbertSym (unitPart (Units.mk0 a ha) : ℚ_[2]) ((unitPart (Units.mk0 b hb))) := by
  set u := unitPart (Units.mk0 a ha)
  set v := unitPart (Units.mk0 b hb)
  by_cases h : hilbertSym (2 : ℚ_[2]) v = 1 ∨ hilbertSym (u : ℚ_[2]) v = 1
  · rcases h with h | h
    · rw [mul_comm, left_mul_eq_of_eq_one h]
    grind [left_mul_eq_of_eq_one h]
  have heq3 : (toZModPow 3) v.val = (3 : ℤ) ∨
      (toZModPow 3) v.val = (-3 : ℤ) := by
    have := ZMod.units_eight (Units.map (toZModPow 3).toMonoidHom (unitPart (Units.mk0 b hb)))
    simp [u, v, twoadic_two_unitPart, omega, Int.negOnePow] at h
    simp [← Units.val_inj] at this h
    tauto
  have heq1 : ((toZModPow 3) u.val = (-1 : ℤ) ∨
      (toZModPow 3) u.val = (3 : ℤ)) ∧
      ((toZModPow 3) v.val = (-1 : ℤ) ∨
      (toZModPow 3) v.val = (3 : ℤ)) := by
    simp only [twoadic_unitPart_unitPart, Int.negOnePow, mul_ite, Nat.reducePow,
      RingHom.toMonoidHom_eq_coe, ← Units.val_inj, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_one, mul_zero, mul_one, pow_ite, zpow_ofNat, pow_zero, pow_one, Units.val_eq_one,
      ite_eq_left_iff, Units.val_neg, Int.reduceNeg, reduceCtorEq, imp_false, Decidable.not_not,
      not_or, not_imp, v, u] at h
    have := ZMod.units_four (Units.map (toZModPow 2).toMonoidHom u)
    have := ZMod.units_four (Units.map (toZModPow 2).toMonoidHom v)
    have cast_u :
        ZMod.castHom (by simp) (R := ZMod (2 ^ 2)) (Units.map (toZModPow 3).toMonoidHom u).val =
        (Units.map (toZModPow 2).toMonoidHom u).val := by
      simp [ZMod.castHom, ← PadicInt.zmod_cast_comp_toZModPow 2 3 (by norm_num)]
    have cast_v :
        ZMod.castHom (by simp) (R := ZMod (2 ^ 2)) (Units.map (toZModPow 3).toMonoidHom v).val =
        (Units.map (toZModPow 2).toMonoidHom v).val := by
      simp [ZMod.castHom, ← PadicInt.zmod_cast_comp_toZModPow 2 3 (by norm_num)]
    simp only [Nat.reducePow, Int.cast_ofNat, Int.reduceNeg, Int.cast_neg,
      RingHom.toMonoidHom_eq_coe, ← Units.val_inj, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_one, Units.val_neg, ZMod.castHom_apply, Int.cast_one] at *
    generalize (toZModPow 2) (unitPart (Units.mk0 a ha)).val = x at *
    generalize (toZModPow 2) (unitPart (Units.mk0 b hb)).val = y at *
    have : x = -1 ∧ y = -1 := by tauto
    rw [← cast_u, ← cast_v] at this
    revert this
    generalize (toZModPow 3) (unitPart (Units.mk0 a ha)).val = x
    generalize (toZModPow 3) (unitPart (Units.mk0 b hb)).val = y
    decide +revert
  have h' : ((toZModPow 3) (unitPart (Units.mk0 a ha)).val = (-1 : ℤ) ∧
      (toZModPow 3) (unitPart (Units.mk0 b hb)).val = (3 : ℤ)) ∨
      ((toZModPow 3) (unitPart (Units.mk0 a ha)).val = (3 : ℤ) ∧
      (toZModPow 3) (unitPart (Units.mk0 b hb)).val = (3 : ℤ)) := by
    revert heq3 heq1
    generalize (toZModPow 3) (unitPart (Units.mk0 a ha)).val = u
    generalize (toZModPow 3) (unitPart (Units.mk0 b hb)).val = v
    decide +revert
  simp only [not_or, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, coe_eq_zero, Units.ne_zero,
    ← eq_neg_one_iff_not_one, Int.reduceNeg] at h
  simp only [h.1, Int.reduceNeg, h.2, mul_neg, mul_one, neg_neg]
  have unit_negone : IsUnit ((-1 : ℤ) : ZMod (2 ^ 3)) := by aesop
  have unit_three : IsUnit ((3 : ℤ) : ZMod (2 ^ 3)) := ⟨⟨3, 3, by aesop, by aesop⟩, by grind⟩
  have unit_negfive : IsUnit ((-5 : ℤ) : ZMod (2 ^ 3)) := ⟨⟨-5, -5, by aesop, by aesop⟩, by grind⟩
  rcases h' with h' | h'
  · rw [ZMod.eq_modsq unit_negone, ZMod.eq_modsq unit_three] at h'
    obtain ⟨⟨s1, hs1⟩, s2, hs2⟩ := h'
    rw [hs1, hs2]
    push_cast
    rw [mul_comm _ 2, ← mul_assoc, mul_square_eq (by aesop) (by aesop),
      eq_one_iff_exists_solution (by aesop) (by aesop)]
    use 1, 1, 1
    simp only [ne_eq, Prod.mk.injEq, one_ne_zero, and_self, not_false_eq_true, one_pow, mul_neg,
      mul_one, sub_neg_eq_add, true_and]
    ring_nf
    exact sub_self 3
  have : ((3 : ℤ) : ZMod (2 ^ 3)) = ((-5 : ℤ) : ZMod (2 ^ 3)) := by decide
  nth_rw 2 [this] at h'
  rw [ZMod.eq_modsq unit_three, ZMod.eq_modsq unit_negfive] at h'
  obtain ⟨⟨s1, hs1⟩, s2, hs2⟩ := h'
  rw [hs1, hs2]
  push_cast
  rw [mul_comm _ 2, ← mul_assoc, mul_square_eq (by aesop) (by aesop),
    eq_one_iff_exists_solution (by aesop) (by aesop)]
  use 1, 1, 1
  simp only [ne_eq, Prod.mk.injEq, one_ne_zero, and_self, not_false_eq_true, one_pow, mul_one,
    sub_neg_eq_add, true_and]
  change (1 : ℚ_[2]) - 2 * (3 : ℚ_[2]) + 5 = 0
  norm_num

/-- Given `a`, `b` in `ℚ_[2]`, the Hilbert Symbol of the unit part of `a` times `2`and `b` is `-1`
to the power of `ε` of the unit part of `a` times `ε` of the unit part of `b` plus `ω` of the
unit part of `b`. -/
lemma twoadic_unitPart_mul_two_unitPart :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * 2) ((unitPart (Units.mk0 b hb))) =
      Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) * epsilon (unitPart (Units.mk0 b hb)) +
      omega (unitPart (Units.mk0 b hb))) := by
  rw [twoadic_mul, twoadic_unitPart_unitPart, twoadic_two_unitPart, Int.negOnePow_add, mul_comm]
  exact_mod_cast rfl

/-- Given `a`, `b` in `ℚ_[2]`, the Hilbert Symbol of the unit part of `a` times `2`and `b` times
`2` is `-1` to the power of `ε` of the unit part of `a` times `ε` of the unit part of `b` plus `ω`
of the unit part of `b` plus `ω` of the unit part of `a`. -/
lemma twoadic_unitPart_mul_two_unitPart_mul_two :
    hilbertSym ((unitPart (Units.mk0 a ha) : ℚ_[2]) * 2) ((unitPart (Units.mk0 b hb)) * 2) =
      Int.negOnePow (epsilon (unitPart (Units.mk0 a ha)) * epsilon (unitPart (Units.mk0 b hb)) +
      omega (unitPart (Units.mk0 b hb)) + omega (unitPart (Units.mk0 a ha))) := by
  set u := unitPart (Units.mk0 a ha) with hu
  set v := unitPart (Units.mk0 b hb) with hv
  have h1 : hilbertSym ((u : ℚ_[2]) * 2) (v * 2) = hilbertSym ((u : ℚ_[2]) * 2) (- u * v) := by
    nth_rw 2 [← mul_right_square_eq (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    rw [show - (u : ℚ_[2]) * v * 2 ^ 2 = - ((u * 2) * (v * 2)) by ring, right_neg_mul]
  have h2 : - u * v = unitPart (Units.mk0 (- a * b) (by aesop)) := by
    have hval : (-(a * b : ℚ_[2])).valuation = a.valuation + b.valuation := by
      rw [show -(a * b : ℚ_[2]) = (-1) * (a * b) by ring,
        Padic.valuation_mul (by norm_num) (mul_ne_zero ha hb),
        Padic.valuation_mul ha hb, show (-1 : ℚ_[2]) = ((-1 : ℚ) : ℚ_[2]) by norm_num,
        Padic.valuation_ratCast]
      norm_num
    ext
    push_cast
    simp [neg_mul, u, v, unitPart, hval, zpow_add₀ (by norm_num : (2 : ℚ_[2]) ≠ 0)]
    ring
  have : epsilon (-1 : ℤ_[2]ˣ) = 1 := by simp [epsilon]; tauto
  have : omega (-1 : ℤ_[2]ˣ) = 0 := by simp [omega]
  rw_mod_cast [h1, h2, twoadic_unitPart_mul_two_unitPart (by aesop) (by aesop), ← h2,
    Int.negOnePow_eq_iff, ← ZMod.intCast_eq_zero_iff_even]
  grind [epsilon_hom_mod2, neg_eq_neg_one_mul, omega_hom_mod2]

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
