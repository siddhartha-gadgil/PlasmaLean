/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallPathEnergy

/-! # Weak tangency on a compact closure -/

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

def NoThrough (S K : Set Space) (W : Space → Space) :=
  ∀ ψ : Space → ℝ, (∀ x ∈ K, ContDiffAt ℝ 1 ψ x) →
    (∫ x in S, fderiv ℝ ψ x (W x)) = 0

variable {R z S w : ℝ → ℝ → ℝ} {U V T : Set Space} {Y : Space → Space}

def TangentTrace (R z : ℝ → ℝ → ℝ) (Y : Space → Space) :=
  ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = Y (torusMap R z q)

def coreSet (R z : ℝ → ℝ → ℝ) := closure (core R z) ∪ range (torusMap R z)

def shellSet (R z S w : ℝ → ℝ → ℝ) :=
  ((closure (core S w) \ core R z) ∪ range (torusMap R z)) ∪ range (torusMap S w)

theorem coreSet_compact (d : StackDomains R z S w U V T) : IsCompact (coreSet R z) :=
  d.ci.union d.inner.periodicTorus.isCompact_range_torusMap

theorem shellSet_compact (d : StackDomains R z S w U V T) : IsCompact (shellSet R z S w) :=
  ((d.co.diff d.oi).union d.inner.periodicTorus.isCompact_range_torusMap).union
    d.outer.periodicTorus.isCompact_range_torusMap

theorem core_sub (d : StackDomains R z S w U V T) : coreSet R z ⊆ U :=
  union_subset d.first (fun _ h => (d.inside h).1)

theorem shell_sub (d : StackDomains R z S w U V T) : shellSet R z S w ⊆ V :=
  union_subset (union_subset d.middle (fun _ h => (d.inside h).2)) (fun _ h => (d.outside h).1)

end Persist

end PlasmaLean.Circular.Construction.Flow
