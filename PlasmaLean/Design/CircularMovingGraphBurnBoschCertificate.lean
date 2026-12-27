/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschBuilder

/-! # Certificate for the complete 8–90 keV interval -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


def integrated : Totals :=
  ⟨4069751753706701817986, 4315378545707483141571,
    430691004345398862412493317067377, 121741853281044223091694026,
    446421118802659666242001, 465191411167830201045834⟩

/-- 1312 checked closed intervals covering the energy window. -/
theorem covered : Segment 128 1440 integrated := by
  burn_cert 128 1440

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
