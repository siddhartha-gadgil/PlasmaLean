import Mathlib.Tactic

/-! A dual polynomial certifies the optimal restoring jet at bandwidth five.
The weights include the sign of each helical mode at the mirror phase. -/

namespace HelicalSelection

/-- The dual Chebyshev polynomial bounds the signed gain on modes 1 through 5.
The two vanishing moments remove its nonconstant coefficients. -/
theorem gain_bound (a b c d e : ℝ)
    (first : a + 2*b + 3*c + 4*d + 5*e = 0)
    (second : a + 4*b + 9*c + 16*d + 25*e = 0)
    (budget : |a| + |b| + |c| + |d| + |e| ≤ 1) :
    a + b + c + d + e ≤ 2 / 7 := by
  have dual : 7 * (a + b + c + d + e) = 2*a - b - 2*c - d + 2*e := by
    linarith
  linarith [le_abs_self a, neg_le_abs b, neg_le_abs c, neg_le_abs d,
    le_abs_self e, abs_nonneg b, abs_nonneg d]

/-- A three-parent combination on modes 1, 3 and 5 attains the bound. -/
theorem winner :
    let a : ℝ := 15 / 28
    let c : ℝ := -5 / 14
    let e : ℝ := 3 / 28
    a + 3*c + 5*e = 0 ∧ a + 9*c + 25*e = 0 ∧
      |a| + |c| + |e| = 1 ∧ a + c + e = 2 / 7 := by
  norm_num

end HelicalSelection

#print axioms HelicalSelection.gain_bound
#print axioms HelicalSelection.winner
