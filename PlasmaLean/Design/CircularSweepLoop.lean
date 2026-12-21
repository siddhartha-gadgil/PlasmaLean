/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSweepBase
public import PlasmaLean.Design.CircularMeridianHomotopy

/-! # Vacuum circulation through a marked deformation in the launch band -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def loopIntegral (B : Space → Space) (Z : ℝ → Plane) :=
  ∫ t in (0:ℝ)..2*π, inner ℝ (B (point (0,Z (-t)))) (deriv (fun u => point (0,Z (-u))) t)

theorem loop_deform (vac : VacuumField V B)
    (ok : ∀ q ∈ S, Travels V B (2*π) (d.chart.C q) ∧ Twists d (back B (2*π)) σ c q)
    {H : Plane → Plane} (sm : ContDiff ℝ 2 H)
    (deg : ∀ s t, H (s,t+2*π) = H (s,t) + ((2*π,0):Plane))
    (mem : ∀ s t, H (s,t) ∈ S) :
    loopIntegral B (fun t => d.chart.C (H (1,t))) =
      loopIntegral B (fun t => d.chart.C (H (0,t))) := by
  let K := fun v : Plane => point (0,d.chart.C (H (v.1,-v.2)))
  obtain ⟨_,_,_,_,chart⟩ := signed_chart d
  have sp : ContDiff ℝ 2 point := by unfold point Axis.position Axis.circle; fun_prop
  have ch : ContDiff ℝ 2 (fun v : Plane => d.chart.C (H (v.1,-v.2))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro v
    exact (chart _ (ok _ (mem v.1 (-v.2))).2.1).1.contDiffAt.comp v
      ((sm.comp (f := fun v : Plane => (v.1,-v.2)) (by fun_prop)).contDiffAt)
  have ck : ContDiff ℝ 2 K := sp.comp (contDiff_const.prodMk ch)
  have per (s t : ℝ) : K (s,t+2*π) = K (s,t) := by
    have e := (chart_periodic d (H (s,-(t+2*π)))).1
    rw [← deg,show -(t+2*π)+2*π = -t by ring] at e
    exact congrArg (fun z => point (0,z)) e.symm
  exact CoilControl.periodic_homotopy vac vac.isOpen ck per
    (fun s _ t => (ends (ok _ (mem s (-t))).1).1.1)

end Persist

end PlasmaLean.Circular.Construction.Flow
