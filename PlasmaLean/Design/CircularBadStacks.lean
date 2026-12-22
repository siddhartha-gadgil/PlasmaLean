/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularBadWindow

/-! # A density-one family of exact equilibria with zero exterior period -/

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

open Stress PhaseData

def ZeroStacks (R z S w : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q x : ℝ) :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Ioi 0 ∧
    Tendsto (fun h => (volume (T ∩ Ioc 0 h)).toReal / h) (𝓝[>] 0) (𝓝 1) ∧
    ∀ t ∈ T, ∃ y ∈ CoilControl.patch x (2*γ) 1, Irrational y ∧
      ExactStack R z S w V F G L μ P Q (Q-L^2*t/μ) y 0

theorem zero_stacks {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {μ P Q L x : ℝ}
    (reg : ∀ U, range (torusMap S w) ⊆ U → StackDomains R z S w domain V U)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = (L • G) (torusMap S w y))
    (pm : 0 < μ)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (win : ZeroWindow (torusMap S w) (G ∘ torusMap S w) x) :
    ZeroStacks R z S w V F G L μ P Q x := by
  obtain ⟨γ,r,pg,pr,T,mt,pt,lim,get⟩ := win
  refine ⟨γ,pg,T,mt,pt,lim,?_⟩
  intro t ht
  obtain ⟨y,hy,irr,tr,col⟩ := get t ht
  refine ⟨y,hy,irr,exact_stack reg vf vg tf tgi tgo pm ji tr pr ?_ col⟩
  rw [sub_sub_cancel,mul_div_cancel₀ _ pm.ne']

end Persist

end PlasmaLean.Circular.Construction.Flow
