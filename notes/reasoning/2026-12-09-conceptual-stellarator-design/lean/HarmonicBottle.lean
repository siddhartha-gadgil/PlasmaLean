module

public import Mathlib.Tactic
public import Mathlib.Basic.Real.Basic

/-! Exact interior and endcap axial field bounds for the degree-seven harmonic bottle.
The physical variables are squared cylindrical radius `u` and squared height `w`.
The Bernstein coordinate for the radius is `4*u`. -/

public noncomputable section

namespace PlasmaLean.Research.HarmonicBottle

/-- Axial field of the selected degree-seven potential. -/
def axial (u w : ℝ) : ℝ :=
  1 + (w - u/2) + 5/8 * (w^2 - 3*w*u + 3*u^2/8)
    - 3/8 * (w^3 - 15*w^2*u/2 + 45*w*u^2/8 - 5*u^3/16)

/-- Cubic in the nonnegative Bernstein monomials, with binomial factors in the inputs. -/
private def cubic (x a b c d : ℝ) : ℝ :=
  a*(1-x)^3 + b*x*(1-x)^2 + c*x^2*(1-x) + d*x^3

private theorem cubic_nonneg {x a b c d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ cubic x a b c d := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx'
  unfold cubic
  positivity

/-- A positive field floor throughout the box. -/
theorem axial_floor {u w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    7303/8192 ≤ axial u w := by
  have cert : 8192 * axial u w - 7303 =
      cubic (4*u) (cubic w 889 10859 24171 11129)
        (cubic w 1643 25665 67521 34283)
        (cubic w 739 18033 60729 34219)
        (cubic w 0 3272 17424 11080) := by
    unfold cubic axial
    ring
  have hn : 0 ≤ 8192 * axial u w - 7303 := by
    rw [cert]
    apply cubic_nonneg (by positivity) (by linarith)
    all_goals apply cubic_nonneg hw hw' <;> norm_num
  linarith

/-- Positive axial field at both endcaps; the bound is attained at their rim. -/
theorem endcap_floor {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    18383/8192 ≤ axial u 1 := by
  have cert : 8192 * axial u 1 - 18383 = cubic (4*u) 49 1043 979 0 := by
    unfold cubic axial
    ring
  have hn : 0 ≤ 8192 * axial u 1 - 18383 := by
    rw [cert]
    apply cubic_nonneg (by positivity) (by linarith) <;> norm_num
  linarith

/-- Calibration at the two points where the displayed field floors are sharp. -/
theorem corner_values : axial (1/4) 0 = 7303/8192 ∧ axial (1/4) 1 = 18383/8192 := by
  norm_num [axial]

#print axioms axial_floor
#print axioms endcap_floor
#print axioms corner_values

end PlasmaLean.Research.HarmonicBottle
