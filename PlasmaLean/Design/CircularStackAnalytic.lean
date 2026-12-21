/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSContinuation
public import PlasmaLean.Design.CircularStackUnique

/-! # Continuation of a vacuum variation from one vanishing jet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set Fields Vacuum

theorem vacuum_analytic {Ω : Set Space} {B : Space → Space} (vac : VacuumField Ω B) :
    AnalyticOnNhd ℝ B Ω := vac.analyticOnNhd

theorem vacuum_flat_unique {Ω : Set Space} (conn : IsPreconnected Ω)
    {B : Space → Space} (vac : VacuumField Ω B) {x : Space} (hx : x ∈ Ω)
    (flat : ∀ n : ℕ, iteratedFDeriv ℝ n B x = 0) :
    EqOn B (fun _ => 0) Ω :=
  analytic_flat_unique conn (vacuum_analytic vac) hx flat

end PlasmaLean.Circular.CoilControl
