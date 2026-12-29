/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphSolidSpine
public import PlasmaLean.Design.CircularMovingGraphInteriorRadial
public import PlasmaLean.Design.CircularJumpAngleStack

/-! # All the reference surfaces in arbitrary prescribed neighbourhoods -/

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

open Stress Metric

open CurvedFace

namespace Solid

variable {R z S w : ℝ → ℝ → ℝ} {B F G : Space → Space} {p : Poly}
    {V : Set Space} {L μ P Q H x b ι : ℝ}

/-- Any admissible second pressure sheet enclosing the first, in the
bounded tube of the reference theorem. This does not select a wall
or use any fact about the realization by coils. -/
theorem enclosing (e : EmbeddedTorus S w) (pr : ∀ a t, 0 < S a t)
    (ne : (core R z).Nonempty) (inc : closure (core R z) ⊆ core S w)
    (thin : ∀ x ∈ closure (core S w), infDist x mirrorAxis < 1) : Filled S w :=
  solid e pr ((tube_compact 1).of_isClosed_subset isClosed_closure
    (fun x hx => (thin x hx).le)) (ne.mono (subset_closure.trans inc))

/-- Apply directly to any output of the cancelling return construction.
Here boundedness even follows from the domain clause of the stack. -/
theorem angled (d : AngledStack R z S w V F G L μ P Q H x b)
    (tor : FieldTorus B S w ι) (ne : (core R z).Nonempty) : Filled S w := by
  obtain ⟨_,_,_,dom,_⟩ := d
  exact solid dom.outer tor.R_pos dom.co (ne.mono dom.nested)

/-- Every reference suspension in a radial band with positive inner
radius carries a labelled solid torus centred on the prescribed circle. -/
theorem suspension (s : InteriorSeed p) {a b : ℝ} (pa : 0 < a) (pb : b < 1)
    (band : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo a b}) : Centered s.R s.z := by
  have d (y) : torusRadius s.R s.z y ∈ Ioo a b := band (s.contains (mem_range_self y))
  have hi := core_outer s.tor (pa.trans ((d 0).1.trans (d 0).2)) pb (fun q => (d q).2)
  have cp : IsCompact (closure (core s.R s.z)) :=
    (tube_compact b).of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy => (show infDist y mirrorAxis < b from hi hy).le)
        (tube_compact b).isClosed)
  apply centered s.tor.2.2.2.2.1 (s.tor.2.1 1 one_pos).R_pos cp
  exact fun y hy => core_inner (fun q => (d q).1.le)
    (show infDist y mirrorAxis < a from (infDist_zero_of_mem hy).trans_lt pa)

/-- Both suspensions from any radial pair, before the coils are introduced. -/
theorem reference_pair (s o : InteriorSeed p) {a b c : ℝ}
    (pa : 0 < a) (ab : a < b) (bc : b < c) (pc : c < 1)
    (si : s.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo a b})
    (so : o.collar ⊆ {x | infDist x mirrorAxis ∈ Ioo b c}) :
    Centered s.R s.z ∧ Centered o.R o.z :=
  ⟨suspension s pa (bc.trans pc) si, suspension o (pa.trans ab) pc so⟩

end Solid

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
