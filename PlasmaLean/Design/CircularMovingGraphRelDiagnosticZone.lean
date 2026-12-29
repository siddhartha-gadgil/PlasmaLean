/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelDiagnosticWindow
public import PlasmaLean.Design.CircularMovingGraphRelZone

/-! # Fast helium per unit instantaneous fusion rate in the protected zones -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
open MeasureTheory Set PlasmaLean.Circular.Construction.Flow.Persist.Burn

namespace Diagnostic

open Kernel

variable {a : Preparation} {c N t : ℝ}

/-- The event-rate comparison comes from the physical hazard of the two
depleting fuel populations. The trajectory starts with zero fast helium. -/
theorem zone (z : Zone a c N) (h : t ∈ Icc (0:ℝ) 10) :
    z.s.fast t / (rates z.fit a.ht z.d).rate t ∈ Icc (span 3 t) (span 2.957 t) := by
  refine window h.1 (rate_pos z.d h) z.s.zf (fun s j => z.s.df s (Icc_subset_Icc_right h.2 j)) ?_
  intro s j
  exact rate_compare z.d (hazard_lt z.fit a.ht z.d).le (Icc_subset_Icc_right h.2 j) h j.2

theorem zone_numeric (z : Zone a c N) (h : t ∈ Icc (2:ℝ) 10) :
    z.s.fast t / (rates z.fit a.ht z.d).rate t ∈ Ioo 0.3325 0.3382 :=
  numeric h.1 (zone z ⟨(by norm_num : (0:ℝ) ≤ 2).trans h.1,h.2⟩)

end Diagnostic

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
