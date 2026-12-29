/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorPredictorDefect

/-! # Covariance of the square-root Hamiltonian under a triangular angle change -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {s b γ σ L A B T r h E J : ℝ} {d e : Data} {Q : Newton.Angular}
variable {t m M β : ℝ} {R S : MetricSheet t m M β} {i j : Newton.Angular}

/-- The two metric tensors and potential differentials in coordinates
with differential (dx,dt) ↦ (u dx + v dt,dt). The old potential is
first corrected by a differential (p,k). -/
structure CovariantAt (R S : MetricSheet t m M β) (z y : Newton.Angles)
    (u v p k : ℂ) : Prop where
  a : S.f.a y = u^2*R.f.a z + 2*u*v*R.f.b z + v^2*R.f.c z
  b : S.f.b y = u*R.f.b z + v*R.f.c z
  c : S.f.c y = R.f.c z
  e : S.f.e y = R.f.e z
  first : u*S.P y = p + R.P z
  second : S.Q y + v*S.P y = R.Q z + k

namespace CovariantAt
variable {z y : Newton.Angles} {u v p k : ℂ} (a : CovariantAt R S z y u v p k)
include a

theorem det : S.f.det y = u^2*R.f.det z := by
  rw [ComplexMetric.det,ComplexMetric.det,a.a,a.b,a.c]
  ring

theorem level : S.f.level t y = R.f.level t z := by rw [ComplexMetric.level,a.e]; rfl

theorem root : S.f.root t y (S.P y) = R.f.root t z (p+R.P z) := by
  rw [ComplexMetric.root,ComplexMetric.root,ComplexMetric.disc,ComplexMetric.disc,
    a.level,a.c,a.det,← a.first]
  congr 1
  ring

/-- The discriminant is unchanged, so the branch of the square root is
also unchanged. The speed transforms affinely and the twist quadratically. -/
theorem equations (n : R.f.c z ≠ 0) :
    S.H y (y.1,0) = R.H z (z.1,p) + k ∧
    S.V y (y.1,0) = u*R.V z (z.1,p) + v ∧
    S.bend y (y.1,0) = u^2 * R.bend z (z.1,p) := by
  simp only [MetricSheet.H,ComplexMetric.relativeH,ComplexMetric.H,MetricSheet.V,
    ComplexMetric.relativeV,ComplexMetric.V,MetricSheet.bend,ComplexMetric.Q,zero_add,
    Prod.mk.eta,a.root,a.det,a.level,a.b,a.c]
  have f : S.Q y = R.Q z+k-v*S.P y := eq_sub_of_add_eq a.second
  refine ⟨?_,?_,?_⟩
  · rw [f,add_mul,show u * R.f.b z * S.P y = R.f.b z * (p + R.P z) by
      rw [← a.first]; ring]
    field_simp
    ring
  · rw [show u^2 * R.f.det z * S.P y = u * (R.f.det z * (p+R.P z)) by
      rw [← a.first]; ring]
    rw [mul_div_assoc,add_right_comm,← mul_add]
    field_simp
  ring

end CovariantAt

/-- Covariance of the ordinary tensor and the potential suffice to
identify the nonlinear predictor with the actual corrected sheet. -/
theorem Loss.transfer (loss : Loss b γ σ) (u : (Data.metric R).OnStrip b s A)
    (twist : StripFunction s L Q) (qr : RealTrace Q) (room : 2*σ < s)
    (a : Admissible R b (s-σ-σ)) {s' : ℝ} (ps : 0 < s') (g : ZeroRegular S s')
    (c : ∀ x y : ℝ, let z : Newton.Angles := (x,y)
      let d := Data.metric R
      CovariantAt R S z (lift (d.label b Q) z)
        (1+dx (d.phase b Q) z) (dt (d.phase b Q) z) (d.P b z)
        (dt (solve b d.energy) z - mean d.energy)) :
    Transfer (Data.metric R) S b Q := by
  intro x y z v
  have a₀ := a z (by simp [z,Newton.strip,show 0 < s-σ-σ by linarith])
  have n : R.f.c z ≠ 0 := a₀.good.nz
  have m : v ∈ Newton.strip s' := by
    simp [v,lift,Data.label,z,Newton.strip,(loss.real u twist qr room).2.2.1 x y,ps]
  obtain ⟨e,f,j⟩ := (c x y).equations n
  refine ⟨?_,f,?_⟩
  · rw [e,Data.updatedH,add_sub_assoc]
    rfl
  rw [curvature,(g v m).deriv.2.2.2,Data.updatedQ,(Data.fibers_metric a₀).2.2]
  exact j

end Predictor

end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
