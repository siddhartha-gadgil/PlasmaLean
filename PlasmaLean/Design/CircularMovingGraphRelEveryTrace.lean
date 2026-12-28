/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryStream

/-! # Continuous test balances for arbitrary time slices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}
open Sample Transport
variable {φ : Weight} (w : WholePulse b P m q rate S L R M g x₀ U H J)


theorem primitive {a : ℝ → ℝ} (ps : 0 ≤ S) (i : IntegrableOn a (Ioc 0 S)) :
    ContinuousOn (fun t => ∫ s in (0:ℝ)..t, a s) (Icc 0 S) := by
  have k := intervalIntegral.continuousOn_primitive_interval'
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ps).mpr i) left_mem_uIcc
  rw [uIcc_of_le ps] at k
  exact k

include w in
theorem rhs (ps : 0 ≤ S) (pm : 0 ≤ M)
    (mh : Measurable H) (ih : IntegrableOn H (ball 0 (R+1))) (mp : ∀ i, 0 < m i)
    (hr : ∀ i, Measurable (rate i)) (sg : Singular L rate)
    (a : Test φ) (d : ∀ i, ContDiff ℝ 2 (φ i)) :
    ContinuousOn (fun t => kineticRHS b P m q rate t L g x₀ U H J φ) (Icc 0 S) := by
  have c := primitive ps (reaction w pm a)
  have j := primitive ps (stream w pm mh ih mp a (fun i => (d i).of_le (by simp)))
  suffices h : ContinuousOn (fun t => angularLimit t L g φ rate) (Icc 0 S) from
    (continuousOn_const.add (c.add h)).add j
  have l := (angle w pm a d hr sg le_rfl).1
  refine (primitive ps l.integral_prod_left).congr ?_
  intro t ht
  dsimp only
  erw [(angle w pm a d hr sg ht.2).2,intervalIntegral.integral_of_le ht.1]
  exact integral_prod _ (angle w pm a d hr sg ht.2).1

end Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}

/-- The physical law determines a jointly measurable representative on the
entire closed prefix, including the prescribed launch and the final time. -/
theorem WholePulse.every (w : WholePulse b P m q rate S L R M g x₀ U H J)
    (ps : 0 < S) (pm : 0 ≤ M)
    (mh : Measurable H) (ih : IntegrableOn H (ball 0 (R+1))) (mp : ∀ i, 0 < m i)
    (hr : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate) :
    ∃ u, Every.Traces b P m q rate S L R M g x₀ U H J u :=
  Every.build w ps pm fun _ => Every.rhs w ps.le pm mh ih mp hr sg

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
