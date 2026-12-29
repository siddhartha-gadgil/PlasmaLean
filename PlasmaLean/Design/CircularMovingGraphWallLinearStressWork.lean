/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressUnique

/-! # The annular residual as a continuous functional on the full form domain -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (e : Strain u s) (k : Audit.Labels u s)
  (x : s.V) (w : Dilation.KineticSpace v)

/-- Continuous extension of the middle displacement work, using the physical
mass field. The argument is a test displacement. -/
def work : s.V →L[ℝ] ℝ :=
  μ⁻¹ • ((innerSL ℝ (e.B₂ x)).comp e.B₂) +
  (γ*q) • ((innerSL ℝ (e.d₂ x)).comp e.d₂) -
  σ • ((innerSL ℝ (shellField v σ w)).comp ((shellField v σ).comp s.j))

theorem work_apply (y : s.V) :
    work u s e x w y = μ⁻¹ * ⟪e.B₂ x,e.B₂ y⟫ + γ*q*⟪e.d₂ x,e.d₂ y⟫ -
      σ*⟪shellField v σ w,shellField v σ (s.j y)⟫ := rfl

/-- On original tests this is exactly the spatial residual, without a time
derivative and with no boundary values assumed for the background strains. -/
theorem work_eq (hs : 0 < σ) (a : Motion i o Ψ) :
    work u s e x w (s.i a) = (Audit.residual u s e k x w).middle (Y a) := by
  have c := (valid a).cy
  rw [work_apply,e.eq₂,e.eq₅,s.lift,shell_mass hs]
  dsimp only [Audit.residual,plasma,magnetic]
  erw [tested (frozen_local_mem (cp_middle v) v.shellVac.isOpen
    ((inc_middle v).trans v.dom.middle) c v.shellVac.contDiffOn),
    tested (mem (cp_middle v) (continuous_fieldDiv c)),tested (mem (cp_middle v) c.continuous)]
  rfl

/-- Only the annular displacement determines the annular work. -/
theorem work_congr (hs : 0 < σ) {y z : s.V}
    (h : shellField v σ (s.j y) = shellField v σ (s.j z)) :
    work u s e x w y = work u s e x w z := by
  obtain ⟨c,d⟩ := unique (cp_middle v) (middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo)
    (shell_strain u s e hs y) (shell_strain u s e hs z) h
  rw [work_apply,work_apply,h,c,d]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
