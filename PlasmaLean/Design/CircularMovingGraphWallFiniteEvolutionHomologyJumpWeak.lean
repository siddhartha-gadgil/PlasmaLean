/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyJumpTest

/-! # The full weak momentum equation measures the adiabatic defect -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Jump

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {φ : Space → ℝ} {k T : ℝ} {P : ℝ → Space ≃ₜ Space}

variable {m : Paths} {r : ℝ} {c : Space} {Ω : Set Space} {X V : Space → Space}


theorem div_shell (f : ContDiff ℝ 1 V) (k : HasCompactSupport V) (h : tsupport V ⊆ core v.S v.w) :
    (∫ x in core v.S v.w \ core v.R v.z, fieldDiv V x) =
      -(∫ x in core v.R v.z, fieldDiv V x) := by
  rw [setIntegral_sdiff v.dom.oi.measurableSet (Rest.div_int v.dom.co f)
    (subset_closure.trans v.nested),Rest.zero_div v.dom.co v.dom.oo.measurableSet f k
    (fun _ hx => image_eq_zero_of_notMem_tsupport (fun j => hx (h j))),zero_sub]

include u

theorem weak (a : MotionOn v W m I) (ht : t ∈ I)
    (w : Momentum v W μ p q ρ σ γ m t Y)
    (h : Collar (core v.R v.z) (core v.S v.w) Ω r c m t)
    (f : ContDiff ℝ 1 V) (k : HasCompactSupport V) (z : tsupport V ⊆ Ω) :
    μ * (p-q) * defect r γ * (∫ x in core v.R v.z, fieldDiv V x) =
      μ * ρ * (∫ x in core v.R v.z, ⟪V x,acceleration m.inner t x⟫) +
      μ * σ * (∫ x in core v.S v.w \ core v.R v.z, ⟪V x,acceleration m.shell t x⟫) := by
  have i : Images (core v.R v.z) (core v.S v.w) m t :=
    ⟨a.coreImage _ ht,a.shellImage _ ht⟩
  obtain ⟨l,b,d⟩ := h.pull i (subset_closure.trans v.nested) z
  have g := transported_smooth r c f
  have y := paired g d w
  have j : ∀ᵐ x ∂volume.restrict (core v.R v.z), x ∈ interior (core v.R v.z) := by
    rw [v.dom.oi.interior_eq]
    exact ae_restrict_mem v.dom.oi.measurableSet
  rw [work h.positive h.opened h.inner z l (inner_side v) a.inner (a.corePos t ht) j f g,
    work h.positive h.opened h.shell z b (middle_side u) a.shell (a.shellPos t ht)
      shell_interior f g,div_shell f k (z.trans h.inside)] at y
  linear_combination r⁻¹^2 * (static_pair u f (z.trans h.inside)) - y

end Jump

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
