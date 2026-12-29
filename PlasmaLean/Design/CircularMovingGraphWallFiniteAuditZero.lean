/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditDensity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReducedTrial

/-! # Equality in the two flux and thermal estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

/-- If the weighted half derivative of a regular height vanishes,
then the entire continuous height vanishes, including its constant mode. -/
theorem trace_zero (cf : FiniteLift.Regular f) (h : i.loadHalf f ≤ 0) : f = 0 := by
  obtain ⟨k,_,t⟩ := Reduced.fourth i
  have e := le_antisymm h (i.loadHalf_nonneg f)
  have a := t f cf
  rw [e,mul_zero] at a
  have z : size 1 f ≤ 0 := by
    by_contra! pos
    exact (not_lt.mpr a) (pow_pos pos _)
  funext x
  exact norm_le_zero_iff.mp ((cf.value x).trans z)

/-- The magnetic response on a fixed region is its original increment. -/
theorem response_zero (B X : Space → Space) : response 0 B X = X := by
  have a : frozen 0 B = 0 := by
    unfold frozen
    funext x
    simp [cross,fieldCurl,curlOp]
  rw [response,a,add_zero]

/-- Zero square integral determines the full L² class. -/
theorem energy_zero {D : Set Space} (h : MemLp X 2 (volume.restrict D))
    (e : Load.energy D X ≤ 0) : X =ᵐ[volume.restrict D] 0 := by
  have k : 0 ≤ (fun x => ‖X x‖^2) := fun _ => sq_nonneg _
  have a := (integral_eq_zero_iff_of_nonneg k (square_int h)).mp
    (le_antisymm e (integral_nonneg k))
  filter_upwards [a] with x hx
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Zero relative compression in the identity chart forces unit density a.e. -/
theorem mass_zero {D : Set Space} {B : Space → Space} {m : Space → ℝ}
    (s : Side D B) (mass : Mass D γ m) (pp : 0 < p) (pg : 1 < γ)
    (h : (∫ x in D, compression 0 m p γ x) ≤ 0) :
    m =ᵐ[volume.restrict D] (fun _ => (1 : ℝ)) := by
  have z (x : Space) : pathJac 0 1 x = 1 := by
    have d : (ContinuousLinearMap.id ℝ Space).det = 1 := LinearMap.det_id
    simp [pathJac,d]
  have dv (x : Space) : 0 < pathJac 0 1 x := by rw [z]; exact one_pos
  have i := compression_int s mass (V := 0) contDiff_const dv p
  have p' : 0 ≤ᵐ[volume.restrict D] compression 0 m p γ :=
    mass.pos.mono (fun x hx => heat_nonneg pp.le pg (dv x) hx)
  have a := (integral_eq_zero_iff_of_nonneg_ae p' i).mp
    (le_antisymm h (integral_nonneg_of_ae p'))
  filter_upwards [a,mass.pos] with x hx xn
  exact (Euler.heat_zero_iff pp pg xn).mp (by simpa only [compression,z,Pi.zero_apply] using hx)

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
