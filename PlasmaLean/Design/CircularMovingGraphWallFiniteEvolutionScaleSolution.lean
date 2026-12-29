/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionScaleWork

/-! # Transfer of the ideal dynamics with both mass densities unchanged -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum

namespace Scale

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F}
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {L : ℝ} (pl : 0 < L) {R : ℝ → Space ≃ₜ Space} {Φ : Space ≃ₜ Space}
    {X Z V B : Space → Space} {m : Paths}

include pl

theorem momentum (mw : MeasurableSet W)
    (h : Evolution.Momentum v W μ p q ρ σ γ m (L⁻¹*t) Y) :
    Momentum L v W μ p q ρ σ γ (paths pl m) t (Y ∘ Dilation.back L) := by
  intro X Z V a
  have f := h _ _ _ (pull_admissible pl a)
  have d := v.dom.oi.measurableSet
  have e := v.dom.oo.measurableSet
  dsimp only [paths]
  rw [work_integral pl d,work_integral pl (e.diff d),gap_integral pl (mw.diff e),
    ← mul_add,← mul_add,f,mul_zero]

theorem equations (mw : MeasurableSet W)
    (h : Evolution.Equations v H W μ p q ρ σ γ m (L⁻¹*t)) :
    Equations L v H W μ p q ρ σ γ (paths pl m) t := by
  obtain ⟨Y,g,f⟩ := h
  exact ⟨Y ∘ Dilation.back L,vacuum pl (mw.diff v.dom.oo.measurableSet) g,momentum pl mw f⟩

variable {S : Set ℝ}

theorem motion (k : MapsTo (fun t => L⁻¹*t) S I) (h : Evolution.MotionOn v W m I) :
    MotionOn L v W (paths pl m) S := by
  refine ⟨regular pl h.inner,regular pl h.shell,regular pl h.gap,
    fun _ ht => oriented pl (h.corePos _ (k ht)),
    fun _ ht => oriented pl (h.shellPos _ (k ht)),
    fun _ ht => chart pl (h.chart _ (k ht)),?_,?_⟩
  · intro t ht
    dsimp only [paths]
    rw [path_image,path_image,h.coreImage _ (k ht)]
  intro t ht
  dsimp only [paths]
  rw [path_image,path_image,h.shellImage _ (k ht)]

/-- For any interval of validity, expand all three regions and the
time variable by the same factor, keeping pressure and density fixed. -/
theorem solution (mw : MeasurableSet W) (k : MapsTo (fun t => L⁻¹*t) S I)
    (h : Evolution.Solution v H W μ p q ρ σ γ m I) :
    Solution L v H W μ p q ρ σ γ (paths pl m) S :=
  ⟨motion pl k h.motion,launch pl h.launch,h.innerMass,h.shellMass,h.adiabatic,
    fun _ ht => equations pl mw (h.equations _ (k ht))⟩

end Scale
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
