/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphEnergyLawFrozen

/-! # Real quadratic laws for the action of the realized equilibrium -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Stress Load
variable {K : Set Space} {n : ℕ} {j : Jet K n} {A B D E : Map3} {l : ℝ}
variable {v : TraceVacuum l j A B D E} {H : Space → Space} {N M : Map3} {u w : MotionData}

private theorem shell_bound (v : TraceVacuum l j A B D E) :
    core v.S v.w \ core v.R v.z ⊆ closure (core v.S v.w) \ core v.R v.z :=
  fun _ hx => ⟨subset_closure hx.1,hx.2⟩

/-- Real scaling of the full action involves the square of the amplitude. -/
theorem action_smul (μ γ p q a : ℝ) (f : Admissible v H N M u) :
    action v H N M μ γ p q (a • u) = a^2 * action v H N M μ γ p q u := by
  have x := frozen_energy_smul a f.cv v.dom.ci v.dom.oi.measurableSet subset_closure
    v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
  have y := frozen_energy_smul a f.cw (v.dom.co.diff v.dom.oi)
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) (shell_bound v)
    v.shellVac.isOpen v.dom.middle v.shellVac.contDiffOn
  simp only [action,movedQuadratic, Prod.smul_fst,Prod.smul_snd]
  rw [x,y,Load.energy_smul,Load.potential_smul,Load.potential_smul,
    div_smul a f.cv,div_smul a f.cw]
  ring

/-- The coefficient of the mixed term is recovered from one sum of motions. -/
theorem action_cross (μ γ p q a : ℝ) (f : Admissible v H N M u) (g : Admissible v H N M w)
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    action v H N M μ γ p q (a • u + w) = a^2 * action v H N M μ γ p q u +
      action v H N M μ γ p q w + a * (action v H N M μ γ p q (u+w) -
      action v H N M μ γ p q u - action v H N M μ γ p q w) := by
  have x := frozen_energy_cross a f.cv g.cv v.dom.ci v.dom.oi.measurableSet subset_closure
    v.coreVac.isOpen v.dom.first v.coreVac.contDiffOn
  have y := frozen_energy_cross a f.cw g.cw (v.dom.co.diff v.dom.oi)
    (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) (shell_bound v)
    v.shellVac.isOpen v.dom.middle v.shellVac.contDiffOn
  simp only [action,movedQuadratic,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add]
  rw [x,y,energy_cross a f.ext.1 g.ext.1,potential_cross a ci f.ch.continuous g.ch.continuous,
    potential_cross a co f.ck.continuous g.ck.continuous,
    div_cross a v.dom.ci subset_closure f.cv g.cv,
    div_cross a (v.dom.co.diff v.dom.oi) (shell_bound v) f.cw g.cw]
  ring

/-- Parallelogram identity without any positivity assumption on the jumps. -/
theorem action_parallelogram (μ γ p q : ℝ) (f : Admissible v H N M u) (g : Admissible v H N M w)
    (ci : Continuous (normalJump (Forms.torusMap v.R v.z) N v.F v.G))
    (co : Continuous (normalJump (Forms.torusMap v.S v.w) M v.G (H+v.correction.Y))) :
    action v H N M μ γ p q (u+w) + action v H N M μ γ p q (u-w) =
      2*(action v H N M μ γ p q u + action v H N M μ γ p q w) := by
  have e := action_cross μ γ p q (-1) g f ci co
  rw [neg_one_smul,add_comm (-w),← sub_eq_add_neg,add_comm w] at e
  rw [e]
  ring

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
