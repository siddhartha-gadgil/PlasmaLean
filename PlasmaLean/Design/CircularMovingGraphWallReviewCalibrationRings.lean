/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationMotion

/-! # The open plasma and vacuum cells give the same tests and densities -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

theorem remove_sheet {i : CurvedFace} {Ψ : Space ≃ₜ Space} {P : Set Space}
    (oi : i.Outward (core i.R i.z)) (reg : RegularMove Ψ)
    (ei : Ψ '' core i.R i.z = P) (Q : Set Space) :
    (volume.restrict (Q \ closure P)) = volume.restrict (Q \ P) := by
  have c : ContDiff ℝ 1 (movedPoint Ψ i) :=
    (reg.smooth.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 15)).comp i.ak.contDiff
  have a : ∀ᵐ y ∂volume, y ∉ range (movedPoint Ψ i) := by
    apply ae_iff.mpr
    simpa only [not_not,ofPred_mem_eq] using graph_range_null c.differentiable_one
  have cl : closure P = P ∪ range (movedPoint Ψ i) := by
    rw [← ei,← Ψ.image_closure,i.closure_core_eq oi,image_union,← range_comp]
    rfl
  apply Measure.restrict_congr_set
  filter_upwards [a] with y hy
  simp only [cl,Set.mem_sdiff,Set.mem_union,hy,or_false]

theorem expand_mass {D E : Set Space} {γ : ℝ} {n : Space → ℝ}
    (m : (volume.restrict D) = volume.restrict E) (a : Mass D γ n) : Mass E γ n := by
  rcases a with ⟨p,c,g,r⟩
  unfold IntegrableOn at c g
  rw [m] at p c g r
  exact ⟨p,c,g,r⟩

theorem expand_flux {D E : Set Space} {Z : Space → Space}
    (s : D ⊆ E) (m : (volume.restrict D) = volume.restrict E)
    (a : NullFlux D Z) : NullFlux E Z := by
  refine ⟨m ▸ a.mem,?_⟩
  rintro A ⟨Ω,o,b,c,k⟩
  rw [← m]
  exact a.test A ⟨Ω,o,(closure_mono s).trans b,c,k⟩

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {V : Space → Space} {Φ : Space ≃ₜ Space} {h γ : ℝ}


abbrev ring₁ (v : TraceVacuum l j A M G F) :=
  core v.S v.w \ closure (core v.R v.z)
abbrev ring₂ (v : TraceVacuum l j A M G F) (W : Set Space) :=
  W \ closure (core v.S v.w)

/-- Open-cell data, with even the plasma tests allowed to be closed on
a neighbourhood, determine the trial used in the joint comparison. -/
def admissible (u : WallData v H μ p q b i o U J D W Ψ C)
    {X Y Z : Space → Space} {n m : Space → ℝ}
    (x : NullFlux (core v.R v.z) X) (y : NullFlux (ring₁ v) Y)
    (z : NullFlux (ring₂ v W) Z)
    (a : Mass (core v.R v.z) γ n) (s : Mass (ring₁ v) γ m) : Trial v W γ where
  X := X
  Y := Y
  Z := Z
  n := n
  m := m
  inner := (plasma_classes u X).1.mp x
  middle := (plasma_classes u Y).2.2.mp (expand_flux
    (sdiff_subset_sdiff_right subset_closure)
    (remove_sheet u.ref.oi u.reg u.inner _) y)
  outer := expand_flux (sdiff_subset_sdiff_right subset_closure)
    (remove_sheet u.ref.oo u.reg u.outer _) z
  coreMass := a
  shellMass := expand_mass (remove_sheet u.ref.oi u.reg u.inner _) s

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
