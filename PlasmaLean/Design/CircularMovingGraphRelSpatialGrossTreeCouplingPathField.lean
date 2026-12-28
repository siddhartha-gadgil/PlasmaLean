/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingPathLorentz

/-! # Extracting the pointwise electric acceleration from the measured kinetic cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}

/-- The electric term in momentum units, (keV/c)/s. The spatial point
is evaluated in metres and the time in seconds. -/
def electricForce (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) :=
  (SI.light / Fusion.keV * SI.charge i) • y.E t x

theorem electricForce_eq (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) :
    electricForce y i t x = (y.u i).A t x 0 := by
  rw [y.acceleration,SI.force,SI.speed,Capped.speedField,smul_zero,smul_zero,
    show cross 0 (y.B t x) = 0 by ext j; fin_cases j <;> simp [cross],add_zero]
  rfl

theorem electricForce_meas (y : SI.System W) (i : Fin 4) :
    Measurable (fun z : State => electricForce y i z.1 z.2.1) := by
  simp only [electricForce_eq]
  exact (y.u i).acceleration.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const)

/-- A momentum-a.e. bound for the Lorentz force is pointwise on the
closed momentum ball, since the SI formula is continuous in momentum. -/
theorem lorentz_bound (y : SI.System W) (i : Fin 4) (t : ℝ) (x p : Space)
    (h : p ∈ closedBall 0 (y.u i).R) :
    ‖lorentz y i (t,x,p)‖ ≤ (y.u i).M := by
  let f := fun v => ‖lorentz y i (t,x,v)‖
  have b : Continuous (fun v => cross (SI.speed i v) (y.B t x)) :=
    Fields.continuous_cross.comp ((SI.speed_smooth i).continuous.prodMk continuous_const)
  have c : Continuous f := by
    unfold f lorentz SI.force
    exact ((continuous_const (y:=SI.light / Fusion.keV * SI.charge i)).smul
      ((continuous_const (y:=y.E t x)).add b)).norm
  have k : (fun v => max (f v) (y.u i).M) =ᵐ[cap (y.u i).R] fun _ => (y.u i).M := by
    filter_upwards [(y.u i).bd t x] with v q
    apply max_eq_right
    have z := q.2.2
    rw [y.acceleration] at z
    exact z
  have e : ball (0:Space) (y.u i).R ⊆ {v | f v ≤ (y.u i).M} := by
    intro v w
    exact max_eq_right_iff.mp (Measure.eqOn_open_of_ae_eq k isOpen_ball
      (c.max continuous_const).continuousOn continuousOn_const w)
  rw [← closure_ball _ (y.u i).pos.ne'] at h
  exact closure_minimal e (isClosed_le c continuous_const) h

/-- Unlike the momentum-a.e. starting hypothesis this bound also
holds at zero momentum. -/
theorem electricForce_bound (y : SI.System W) (i : Fin 4) (t : ℝ) (x : Space) :
    ‖electricForce y i t x‖ ≤ (y.u i).M := by
  rw [electricForce_eq,y.acceleration]
  exact lorentz_bound y i t x 0 (mem_closedBall_self (y.u i).pos.le)

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
