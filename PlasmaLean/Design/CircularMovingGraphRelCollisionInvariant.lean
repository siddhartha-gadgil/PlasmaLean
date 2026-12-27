/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelCollision

/-! # Invariant mass and sharp incident energy comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields
open scoped RealInnerProductSpace

namespace Collision

/-- Difference of the two time components on the incident ball. Factoring
the difference of squares works also at coincident incident momenta. -/
theorem gamma_gap {u v : Space} {b : ℝ} (p : ‖u‖^2 ≤ b) (q : ‖v‖^2 ≤ b) :
    (gamma u-gamma v)^2 ≤ b*‖u-v‖^2 := by
  have a := Real.le_sqrt_of_sq_le p
  have c := Real.le_sqrt_of_sq_le q
  have g : 2 ≤ gamma u+gamma v := by linarith only [gamma_ge u,gamma_ge v]
  have eq : |gamma u-gamma v| * (gamma u+gamma v) = |‖u‖-‖v‖| * (‖u‖+‖v‖) := by
    rw [← abs_of_nonneg (by linarith only [g] : 0 ≤ gamma u+gamma v),
      ← abs_of_nonneg (by positivity : 0 ≤ ‖u‖+‖v‖),← abs_mul,← abs_mul]
    congr 1
    linarith only [gamma_sq u,gamma_sq v]
  have z : |gamma u-gamma v| ≤ Real.sqrt b * ‖u-v‖ := by
    have j := mul_le_mul (abs_norm_sub_norm_le u v) (add_le_add a c)
      (by positivity) (by positivity)
    linarith only [eq,j,mul_le_mul_of_nonneg_left g (abs_nonneg (gamma u-gamma v))]
  have k := pow_le_pow_left₀ (abs_nonneg _) z 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt ((sq_nonneg _).trans p)] at k

namespace Incident

variable (i : Incident)

/-- Relative momentum difference stays bounded even before any relative energy cut. -/
theorem relative_sq : ‖i.u-i.v‖^2 ≤ 0.000856 := by
  have p := incident_ball masses.1 i.deuterium
  have q := incident_ball masses.2.1 i.tritium
  have r := sq_nonneg ‖i.u+i.v‖
  rw [norm_add_sq_real] at r
  rw [norm_sub_sq_real]
  linarith only [p,q,r]

/-- The invariant lies between two multiples of the classical relative momentum square. -/
theorem d_bounds : i.d ∈ Icc (0.999786*‖i.u-i.v‖^2) (‖i.u-i.v‖^2) := by
  have h := gamma_gap (incident_ball masses.1 i.deuterium)
    (incident_ball masses.2.1 i.tritium)
  exact ⟨by unfold d; linarith only [h],sub_le_self _ (sq_nonneg _)⟩

/-- Nonnegativity of the relative invariant. -/
theorem d_nonneg : 0 ≤ i.d := le_trans (by positivity) i.d_bounds.1

/-- The total lab momentum squared depends on the classical collective energy alone. -/
theorem collective : ‖i.P‖^2 = 2*M*i.Z := by
  have m := M_pos
  rw [P,pD,pT,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_of_nonneg positive.1.le,Real.norm_of_nonneg positive.2.1.le,Z,X,E₀,x,x,reduced,
    norm_sub_sq_real]
  field_simp
  unfold M
  ring

/-- Exact relation between the reference energy and scaled relative momentum. -/
theorem classical : D*T*‖i.u-i.v‖^2 = 2*M*i.E₀ := by
  have m := M_pos
  rw [E₀,reduced]
  field_simp

/-- The invariant identity before taking the square root. -/
theorem invariant : i.lab^2-‖i.P‖^2 = M^2+D*T*i.d := by
  rw [lab,I,K,K,P,pD,pT,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,Real.norm_of_nonneg positive.1.le,Real.norm_of_nonneg positive.2.1.le,d,
    norm_sub_sq_real,M]
  have u := congrArg (fun y : ℝ => D*(D+T)*y) (gamma_sq i.u)
  have v := congrArg (fun y : ℝ => T*(D+T)*y) (gamma_sq i.v)
  linarith only [u,v]

/-- The center energy is at least the sum of incident rest masses. -/
theorem W_lower : M ≤ i.W := by
  apply Real.le_sqrt_of_sq_le
  rw [i.invariant]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos positive.1 positive.2.1).le i.d_nonneg)

/-- Positivity of the center energy. -/
theorem W_pos : 0 < i.W := M_pos.trans_le i.W_lower

/-- The exact total four-momentum shell. -/
theorem W_shell : i.lab^2 = i.W^2+‖i.P‖^2 := by
  have p : 0 ≤ i.lab^2-‖i.P‖^2 := by
    rw [i.invariant]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_pos positive.1 positive.2.1).le i.d_nonneg)
  rw [W,Real.sq_sqrt p,sub_add_cancel]

/-- Lab energy is positive and at least the center energy. -/
theorem W_upper : i.W ≤ i.lab := by
  have l : 0 ≤ i.lab := add_nonneg M_pos.le i.lab_bounds.1.1
  apply (sq_le_sq₀ i.W_pos.le l).mp
  rw [i.W_shell]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Exact relative energy identity without dividing by the relative momentum. -/
theorem E_identity : i.E*(i.W+M) = D*T*i.d := by
  unfold E
  linarith only [i.invariant,i.W_shell]

/-- The center motion consumes a nonnegative part of the incident kinetic energy. -/
theorem center : 0 ≤ i.E ∧ i.E ≤ i.I ∧ i.I-i.E ∈ Icc 0 400 := by
  have p := i.W_upper
  unfold lab at p
  unfold E
  refine ⟨sub_nonneg.mpr i.W_lower,?_,⟨?_,?_⟩⟩ <;>
    linarith only [p,i.W_lower,i.lab_bounds.1.2]

/-- Comparison of the actual and Gaussian relative energies with the same input momenta. -/
theorem energy_ratio : i.E ∈ Icc (0.9997*i.E₀) i.E₀ := by
  have m := mul_pos positive.1 positive.2.1
  have z : 0 ≤ i.E₀ := nonneg_of_mul_nonneg_right
    (i.classical.le.trans' (mul_nonneg m.le (sq_nonneg _))) (mul_pos (by norm_num) M_pos)
  have p := mul_le_mul_of_nonneg_left i.d_bounds.1 m.le
  have q := mul_le_mul_of_nonneg_left i.d_bounds.2 m.le
  constructor
  · have c : 0.9997*(i.W+M) ≤ 0.999786*(2*M) := by
      have u := i.W_upper
      unfold lab at u
      linarith only [u,i.lab_bounds.1.2,masses.2.2.1.1]
    apply le_of_mul_le_mul_right _ (add_pos i.W_pos M_pos)
    linarith only [mul_le_mul_of_nonneg_right c z,i.E_identity,p,i.classical]
  · apply le_of_mul_le_mul_right _ (add_pos i.W_pos M_pos)
    linarith only [mul_le_mul_of_nonneg_right i.W_lower z,i.E_identity,q,i.classical]

/-- Laboratory gate for the relative energy used by the cross section. -/
def Accepted : Prop := i.E ∈ Icc 8.9 81.1

/-- The active Gaussian reference panels and the collective energy error. -/
theorem comparison (active : i.Accepted) :
    i.E₀ ∈ Ioo 8 82 ∧ i.Z ∈ Icc 0 400 ∧ |(i.I-i.E)-i.Z| < 0.025 := by
  obtain ⟨l,u⟩ := i.energy_ratio
  have z : 0 ≤ i.Z := nonneg_of_mul_nonneg_right
    (i.collective.le.trans' (sq_nonneg _)) (mul_pos (by norm_num) M_pos)
  have r : i.E₀ ∈ Ioo 8 82 := by constructor <;> linarith only [l,u,active.1,active.2]
  refine ⟨r,⟨z,?_⟩,?_⟩
  · unfold Z
    linarith only [r.1,i.lab_bounds.2.1]
  · rw [abs_lt,Z]
    constructor <;> linarith only [r.2,l,u,i.lab_bounds.2.2.1,i.lab_bounds.2.2.2]

end Incident

end Collision

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
