/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarFrame

/-! # Line elements and measured planar impulse on the corrected faces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Vacuum Forms Stress CoilControl CoilControl.SmoothBoundary
open PhaseData CurvedFace Fields.QSRank Design.RationalStellarator
variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {R z : ℝ → ℝ → ℝ}
    {B F : Space → Space} {U D : Set Space} {σ : ℝ}

/-- The magnetic trace in the frame with outward normal e₂. -/
def components (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space) (q : AnglePoint) :
    Space :=
  let f := B (movedPoint Ψ i q)
  !₂[⟪f,firstAxis Ψ i q⟫,⟪f,secondAxis Ψ i q⟫,⟪f,outward Ψ i q⟫]

/-- Multiply the frame components by the length element. -/
def column (Ψ : Space ≃ₜ Space) (i : CurvedFace) (B : Space → Space) (φ s : ℝ) :=
  ‖poloidal Ψ i (s,φ)‖ • components Ψ i B (s,φ)

theorem column_eq (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ) (B : Space → Space) (φ s : ℝ) :
    column Ψ i B φ s 0 = -σ * torusForm B R z (s,φ) (1,0) := by
  let q := (s,φ)
  change ‖poloidal Ψ i q‖ * ⟪B (movedPoint Ψ i q),firstAxis Ψ i q⟫ = _
  rw [← real_inner_smul_right,firstAxis]
  have nz : ‖poloidal Ψ i q‖ ≠ 0 := by
    rw [speed_eq e m o,norm_ne_zero_iff]
    intro h
    have x := e.immersion q (h.trans (map_zero _).symm)
    simp at x
  rw [smul_inv_smul₀ nz,poloidal_eq e m o,real_inner_smul_right,m]
  rfl

theorem read_column (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ) (φ : ℝ)
    (c : ∀ q, ContinuousAt B (torusMap R z q)) : Readable (column Ψ i B φ) := by
  unfold Readable
  simp_rw [column_eq e m o]
  apply IntervalIntegrable.const_mul
  have cf : Continuous (fun q => torusForm B R z q (1,0)) :=
    (e.toPeriodicC2Torus.continuous_torusForm c).clm_apply continuous_const
  exact (cf.comp (show Continuous (fun x : ℝ => (x,φ)) by fun_prop)).intervalIntegrable _ _

theorem column_period (e : EmbeddedTorus R z) (m : movedPoint Ψ i = torusMap R z)
    (o : Oriented Ψ i (torusMap R z) σ) (B : Space → Space) (φ : ℝ) :
    circulation (column Ψ i B φ) = -σ * Stress.meridional (torusMap R z) B φ := by
  unfold circulation
  simp_rw [column_eq e m o]
  rw [intervalIntegral.integral_const_mul]
  rfl

variable {a : Rel.Kernel.Preparation} {c N : ℝ} (Z : Rel.Kernel.Zone a c N) {t : ℝ}

theorem impulse_smul (e : ℝ) (ht : 0 ≤ t) (left : Bool) (X Y : Space) (r : ℝ) :
    impulse Z e left (r • X) (r • Y) t = r * impulse Z e left X Y t := by
  cases left <;> simp only [from_left Z e ht,from_right Z e ht,PiLp.smul_apply,smul_eq_mul] <;>
    ring

variable {τ b : ℝ} (d : Device τ b)
    (x : Rel.Kernel.Zone d.a c 1) (y : Rel.Kernel.Zone d.a c 0.9)

/-- Free-streaming first response, using the actual unscaled launch
traces. Each term is integrated against its own meridional length
element. The field outside the outer interface includes its correction. -/
def launchImpulse (e t φ : ℝ) :=
  ∫ s in (0:ℝ)..2*π,
    let X := components d.Ψ d.i d.v.F (s,φ)
    let Y := components d.Ψ d.i d.v.G (s,φ)
    let W := components d.Ψ d.o d.v.G (s,φ)
    let Z := components d.Ψ d.o (d.H + d.v.correction.Y) (s,φ)
    ‖poloidal d.Ψ d.i (s,φ)‖ * (impulse x e true X Y t + impulse y e false X Y t) +
    ‖poloidal d.Ψ d.o (s,φ)‖ * impulse y e true W Z t

theorem launch_eq (e : ℝ) (ht : 0 ≤ t) (φ : ℝ) :
    launchImpulse d x y e t φ = sumImpulse x y e t
      (column d.Ψ d.i d.v.F φ) (column d.Ψ d.i d.v.G φ)
      (column d.Ψ d.o d.v.G φ) (column d.Ψ d.o (d.H + d.v.correction.Y) φ) := by
  simp only [launchImpulse,sumImpulse,column,impulse_smul x e ht,impulse_smul y e ht,mul_add]

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
