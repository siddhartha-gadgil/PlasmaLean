/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressAlong

/-! # The field-directed core motion costs no energy in the surrounding vacuum -/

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

variable {a : Motion i o Ψ}

theorem response_vanishes (e : last a = 0) : responseMap u a = 0 := by
  change response u a = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply (ambient u a).2
  intro Z c
  rw [(least u a).1.2 Z c,e]
  simp [facePair]


theorem lift_zero {E : Type} [NormedAddCommGroup E] {P : Set Space} {Z : Space → E}
    (m : MemLp Z 2 (volume.restrict P)) (d : MeasurableSet P) (p : ∀ x ∈ P, Z x = 0) :
    m.toLp Z = 0 := by
  apply Lp.ext
  refine m.coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero E 2 _).symm)
  filter_upwards [ae_restrict_mem d] with x hx
  exact p x hx

theorem Aligned.static (h : Aligned v a) :
    Q₁ i o Ψ v a = 0 ∧ Q₂ i o Ψ v a = 0 ∧ div₁ i o Ψ v a = 0 ∧ div₂ i o Ψ v a = 0 := by
  have md := v.dom.oo.measurableSet.diff v.dom.oi.measurableSet
  refine ⟨lift_zero (frozen_local_mem v.dom.ci v.coreVac.isOpen v.dom.first
      (valid a).cx v.coreVac.contDiffOn) v.dom.oi.measurableSet ?_,
    lift_zero (frozen_local_mem (cp_middle v) v.shellVac.isOpen
      ((inc_middle v).trans v.dom.middle) (valid a).cy v.shellVac.contDiffOn) md ?_,
    lift_zero (mem v.dom.ci (continuous_fieldDiv (valid a).cx)) v.dom.oi.measurableSet ?_,
    lift_zero (mem (cp_middle v) (continuous_fieldDiv (valid a).cy)) md ?_⟩
  · intro x hx
    change frozen (X a) v.F x = 0
    have t : (fun y => cross (X a y) (v.F y)) =ᶠ[𝓝 x] (0 : Space → Space) := by
      filter_upwards [h.core x (subset_closure hx)] with z hz
      rw [hz]
      ext l
      fin_cases l <;> simp [cross]
    rw [frozen,fieldCurl,t.fderiv_eq]
    simp [curlOp]
  · intro x _
    change frozen (Y a) v.G x = 0
    have t : (fun y => cross (Y a y) (v.G y)) = (0 : Space → Space) := by
      rw [h.still]
      funext z
      ext l
      fin_cases l <;> simp [cross]
    rw [frozen,fieldCurl,t]
    simp [curlOp]
  · intro x hx
    change fieldDiv (X a) x = 0
    rw [fieldDiv,(h.core x (subset_closure hx)).fderiv_eq]
    exact v.coreVac.div_eq_zero x hx
  intro x _
  change fieldDiv (Y a) x = 0
  simp [h.still,fieldDiv,divOp]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
