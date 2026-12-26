/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphCascadeJet

/-! # Boundary Sobolev regularity for variable-coefficient weak systems -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff




open Metric


variable {U K V : Set Space} {P Q : AmbientShift} {v w z : gradientSpace U} {n : ℕ}
    {A : ShapeCoefficient}

open GraphMetric


variable (mu : MeasurableSet U) (ck : IsCompact K) (inv : ∀ t, P.move t '' U = U)
    (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, ⟪P.angularNormal Q x,A x (P.angularNormal Q x)⟫ ≠ 0)
    (ia : (matrix U A).IsInvertible) {f : gradientSpace U}

include mu ck inv inq nz ia

private theorem first_order (ca : MatrixData 2 A) (h : Cascade A 2 (matrix U A v))
    (r : DivRep (U ∩ K) 0 (matrix U A v)) : VectorH (U ∩ K) 1 v :=
  conormal_succ mu ck inv inq nz (by norm_num; exact ca.smooth) r
    (h.rate mu inv ca ia) (h.rate mu inq ca ia)
    (vectorH_zero _ _) (vectorH_zero _ _) (vectorH_zero _ _)

theorem Cascade.div_zero (ca : MatrixData 2 A) (h : Cascade A 2 f) :
    DivRep (U ∩ K) 0 f := by
  induction h with
  | source f F c k e =>
    obtain ⟨g,hg,eq⟩ := DivRep.compact_source (V := U ∩ K) inter_subset_left
      (by simpa using c : ContDiff ℝ 2 F) k e
    exact ⟨g,hg.1,eq⟩
  | add f g _ _ a b => exact a.add b
  | sub f g _ _ a b => exact a.sub b
  | step B w c hw ih =>
    exact DivRep.matrix_field mu inter_subset_left (by norm_num; exact c.smooth)
      (first_order mu ck inv inq nz ia ca hw ih)

theorem Cascade.one (ca : MatrixData 2 A) (h : Cascade A 2 (matrix U A v)) :
    VectorH (U ∩ K) 1 v :=
  first_order mu ck inv inq nz ia ca h (h.div_zero mu ck inv inq nz ia ca)

private theorem second_order (ca : MatrixData 3 A) (h : Cascade A 3 (matrix U A v))
    (r : DivRep (U ∩ K) 1 (matrix U A v)) : VectorH (U ∩ K) 2 v := by
  have ca' : MatrixData 2 A := ca.lower (by norm_num)
  exact conormal_succ mu ck inv inq nz (by norm_num; exact ca.smooth) r
    (h.rate mu inv ca ia) (h.rate mu inq ca ia)
    ((h.lower (by norm_num : 2 ≤ 3)).one mu ck inv inq nz ia ca')
    ((h.jet mu inv ca ia).one mu ck inv inq nz ia ca')
    ((h.jet mu inq ca ia).one mu ck inv inq nz ia ca')

theorem Cascade.div_one (ca : MatrixData 3 A) (h : Cascade A 3 f) :
    DivRep (U ∩ K) 1 f := by
  induction h with
  | source f F c k e =>
    exact DivRep.compact_source inter_subset_left (c.of_le (by norm_num)) k e
  | add f g _ _ a b => exact a.add b
  | sub f g _ _ a b => exact a.sub b
  | step B w c hw ih =>
    exact DivRep.matrix_field mu inter_subset_left (by norm_num; exact c.smooth)
      (second_order mu ck inv inq nz ia ca hw ih)

/-- Two Cartesian orders, without any commutativity assumption on the frame. -/
theorem Cascade.two (ca : MatrixData 3 A) (h : Cascade A 3 (matrix U A v)) :
    VectorH (U ∩ K) 2 v :=
  second_order mu ck inv inq nz ia ca h (h.div_one mu ck inv inq nz ia ca)

theorem Cascade.two_iterated (j : ℕ) (ca : MatrixData (3+j) A)
    (h : Cascade A (3+j) (matrix U A v)) (R : AmbientShift) (inr : ∀ t, R.move t '' U = U) :
    VectorH (U ∩ K) 2 (iteratedDeriv j (fun t => R.pullGradient U t v) 0) :=
  (h.iterated mu inr ia j ca).two mu ck inv inq nz ia (ca.lower (by omega))

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
