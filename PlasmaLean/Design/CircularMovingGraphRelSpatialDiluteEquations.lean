/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDilutePhase

/-! # The four SI kinetic equations on an arbitrary dilated clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open MeasureTheory Contract Set Filter Topology
open scoped NNReal ENNReal

open Fields Cuts Cuts.PhaseMoment
open scoped ContDiff RealInnerProductSpace

namespace Dilute

variable {k R t : ℝ} {W : Set Space}

/-- The weak equation is tested at each pair of physical times. The
scattering rate uses the same momentum argument and the physical clock.
There is no rescaling of mass, momentum, speed or electric charge. -/
def Equations (k : ℝ) (s : SI.System W) : Prop :=
  ∀ i : Fin 4, ∀ h : Space → ℝ, ContDiff ℝ ∞ h →
    Weak (region k W) (k*10) (s.u i).R
      (Cuts.part (pull k k⁻¹ (s.u i).f) h)
      (Cuts.forcing (pull k k⁻¹ (s.u i).f) (pull k (k⁻¹^2) (s.u i).S)
        (fun t x => SI.force (SI.charge i) i (field k s.E t x) (field k s.B t x))
        (fun g z => (s.ν i ‖z‖ / k) * Bath.AngleTest.lap g z) h)
      (Cuts.transport (pull k k⁻¹ (s.u i).f) (SI.speed i) h)

theorem equations (p : 0 < k) (s : SI.System W) : Equations k s := by
  intro i h c
  have a : (fun t x => SI.force (SI.charge i) i (field k s.E t x) (field k s.B t x)) =
      pull k k⁻¹ (s.u i).A := by
    funext t x z
    rw [field,field,lorentz,pull,s.acceleration]
  have b : (fun g z => (s.ν i ‖z‖ / k) * Bath.AngleTest.lap g z) =
      turn k (s.u i).Ω := by
    funext g z
    rw [turn,s.scattering,← inv_mul_eq_div,mul_assoc]
  rw [a,b,← s.velocity]
  exact phase p (s.u i) c

end Dilute
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
