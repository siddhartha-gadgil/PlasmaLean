/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressObserved

/-! # The core field defines an admissible displacement with two zero heights -/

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

/-- The annulus stays at rest. The displacement follows the core field up
to and including the common boundary. -/
structure Aligned (v : TraceVacuum l j A B G F) (a : Motion i o Ψ) : Prop where
  edges : first a = 0 ∧ last a = 0
  still : Y a = 0
  core : ∀ x ∈ closure (Core v), X a =ᶠ[𝓝 x] v.F

include u in
theorem along : ∃ a : Motion i o Ψ, Aligned v a := by
  obtain ⟨g,c,_,e⟩ := cut_regular v.dom.ci v.coreVac.isOpen v.dom.first
    (by norm_num : (1:ℕ∞ω) ≤ 2) v.coreVac.contDiffOn
  have h : PlasmaMotion i o Ψ 0 0 g 0 := by
    refine ⟨c,contDiff_const,?_,by simp,by simp⟩
    intro z
    have b : movedPoint Ψ i z ∈ closure (Core v) := by
      rw [Core,← u.inner,← Ψ.image_closure,i.closure_core_eq u.ref.oi]
      exact mem_image_of_mem _ (Or.inr (mem_range_self z))
    rw [(e _ b).self_of_nhds,u.first,v.trace₁]
    exact u.reg.tangent_perp i (K := torusMap v.R v.z) (congrFun u.first) z (v.tangent₁ z)
  exact ⟨⟨(0,0,g,0),h⟩,⟨⟨rfl,rfl⟩,rfl,e⟩⟩

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
