/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepConstruction
public import PlasmaLean.Theory.Fields.FormFluxSurfacePeriods

/-! # Poloidal periods on the launch section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract
open scoped RealInnerProductSpace

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}

theorem period_zero {Z : ℝ → Plane} (B : Space → Space)
    (a : AnalyticOnNhd ℝ (torusMap R z) univ)
    (eq : ∀ t, torusMap R z (t,0) = point (0,Z (-t))) :
    poloidalPeriod B R z 0 = ∫ t in (0:ℝ)..2*π,
      inner ℝ (B (point (0,Z (-t)))) (deriv (fun u => point (0,Z (-u))) t) := by
  apply intervalIntegral.integral_congr
  intro t _
  have line : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) ((1,0) : Plane) t :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d : HasDerivAt (fun u => torusMap R z (u,0))
      (fderiv ℝ (torusMap R z) (t,0) (1,0)) t :=
    by
      have a' := (a (t,0) (mem_univ _)).differentiableAt.hasFDerivAt
      exact a'.comp_hasDerivAt (f := fun s : ℝ => (s,(0:ℝ))) t line
  rw [funext eq] at d
  dsimp only
  rw [d.deriv,← eq]
  rfl

theorem central_zero (d : SectionWitness F R z ι) (inside : ∀ x, d.Z x ∈ F.LaunchDomain) :
    ∀ t, torusMap R z (t,0) = point (0,d.Z (-t)) := by
  intro t
  have ht : (0:ℝ) ∈ Ioo (-(2*π)) (2*π) := ⟨neg_neg_of_pos two_pi_pos,two_pi_pos⟩
  have init : F.u (d.Z (-t)) 0 = d.Z (-t) := (interior_subset (inside (-t))).1
  simp [torusMap,d.radial,d.height,d.turn.chart _ _ ht,init]
  exact cyl_position _ _

theorem swept_zero {V : Set Space} {B : Space → Space} {Z : ℝ → Plane}
    (vac : VacuumField V B) (tx : ∀ u, Travels V B (2*π) (Z u)) (ω : ℝ) (k : ℤ) :
    let Y := suspend (track B) Z (ω/(2*π))
    ∀ t, torusMap (fun x t => 1+(Y (k*t-x) t).1) (fun x t => (Y (k*t-x) t).2)
      (t,0) = point (0,Z (-t)) := by
  intro Y t
  have init := (track_path vac (tx (-t))).1
  have zero : turnAngle 0 = 0 := (toIcoMod_eq_self two_pi_pos).mpr
    ⟨le_rfl,by simpa using two_pi_pos⟩
  simp [torusMap,Y,suspend,zero,init]
  exact cyl_position _ _

end PlasmaLean.Circular.Construction.Flow.Persist
