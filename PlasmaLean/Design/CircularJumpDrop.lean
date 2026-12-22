/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularJumpFamily

/-! # A nonempty interval of exact pressure drops at fixed separation -/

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

theorem fixed_drop {R z S w : ℝ → ℝ → ℝ} {V : Set Space} {F G : Space → Space}
    {μ P Q L x β γ : ℝ}
    (reg : ∀ U, range (torusMap S w) ⊆ U → StackDomains R z S w domain V U)
    (vf : VacuumField domain F) (vg : VacuumField V (L • G))
    (tf : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = F (torusMap R z y))
    (tgi : ∀ y, ∃ v, fderiv ℝ (torusMap R z) y v = (L • G) (torusMap R z y))
    (tgo : ∀ y, ∃ v, fderiv ℝ (torusMap S w) y v = (L • G) (torusMap S w y))
    (pm : 0 < μ) (pl : 0 < L)
    (ji : ∀ y, ‖(L • G) (torusMap R z y)‖^2 = ‖F (torusMap R z y)‖^2 + 2*μ*(P-Q))
    (freq : x ∈ CoilControl.retained γ 3)
    (win : JumpWindow (torusMap S w) (G ∘ torusMap S w) x β γ) :
    ∀ ξ : ℝ, 0 < ξ → ∃ Δ : ℝ, 0 < Δ ∧ ∀ H : ℝ, H < Q → Q-H < Δ →
      ∃ b : ℝ, |b-β| < ξ ∧ ExactStack R z S w V F G L μ P Q H x b := by
  obtain ⟨r,C,δ,e,pr,pc,pd,pe,get⟩ := win
  intro ξ px
  obtain ⟨a,pa,ha⟩ := exists_between (lt_min one_pos (div_pos px pc))
  have fit : x ∈ CoilControl.patch x (2*γ) 1 := ⟨by simpa using freq,by constructor <;> linarith⟩
  obtain ⟨b,_,bd,go⟩ := get a pa (lt_min_iff.mp ha).1.le x fit (by rw [sub_self,abs_zero]; positivity)
  refine ⟨a*δ*L^2/μ,by positivity,?_⟩
  intro H hq small
  let t := μ*(Q-H)/L^2
  have pt : 0 < t := div_pos (mul_pos pm (sub_pos.mpr hq)) (by positivity)
  have lt : t < a*δ := (div_lt_iff₀ (by positivity : 0 < L^2)).mpr
    (by linarith [(lt_div_iff₀ pm).mp small])
  obtain ⟨tr,col⟩ := go t pt.le lt
  refine ⟨(b t).re,?_,exact_stack reg vf vg tf tgi tgo pm ji tr pr
    (by unfold t; field_simp) col⟩
  have m := bd t (by simpa [mem_ball,abs_of_pos pt] using lt)
  simpa using ((Complex.abs_re_le_norm _).trans m).trans_lt
    ((lt_div_iff₀ pc).mp (lt_min_iff.mp ha).2)

end Persist

end PlasmaLean.Circular.Construction.Flow
