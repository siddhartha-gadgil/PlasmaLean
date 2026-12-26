/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphMixedShifts

/-! # Strong mixed angular derivatives of the weak shape fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Topology
open Set Fields MeasureTheory
open scoped ShapeCoefficient RealInnerProductSpace

open Vacuum Fields.QSRank
namespace AmbientShift

open scoped ContDiff





variable {P Q : AmbientShift} {U : Set Space} (mu : MeasurableSet U)
    (inv : ∀ t, P.move t '' U = U) (inq : ∀ t, Q.move t '' U = U)
    (comm : ∀ t u x, P.move t (Q.move u x) = Q.move u (P.move t x))

/-- Strong infinitesimal gradient action. -/
def orbitJet (P : AmbientShift) (v : gradientSpace U) : gradientSpace U :=
  deriv (fun t => P.pullGradient U t v) 0

include inv inq in
theorem joint_image (t : ℝ) : (P.joint Q comm).move t '' U = U := by
  change (P.move t ∘ Q.move t) '' U = U
  rw [image_comp,inq,inv]

include mu inv inq

/-- Composition of the two pullbacks agrees on the completed gradient space. -/
theorem joint_pull (t : ℝ) (v : gradientSpace U) :
    (P.joint Q comm).pullGradient U t v = Q.pullGradient U t (P.pullGradient U t v) := by
  refine (testMap_dense U).induction_on (p := fun z =>
    (P.joint Q comm).pullGradient U t z = Q.pullGradient U t (P.pullGradient U t z))
    v (isClosed_eq ((P.joint Q comm).pullGradient U t).continuous
      ((Q.pullGradient U t).continuous.comp (P.pullGradient U t).continuous)) ?_
  intro u
  rw [(P.joint Q comm).pullGradient_test mu (joint_image inv inq comm),
    P.pullGradient_test mu inv,Q.pullGradient_test mu inq]
  rfl

open GraphMetric
variable {n : ℕ} {work : (Space → Space) → ℝ} {v : gradientSpace U}

include comm in
/-- For each pair of commuting angular generators, pure and mixed second
derivatives exist as strong derivatives in the energy space. -/
theorem orbitJet_derivative (h : RegularField n U work v) (hn : 2 ≤ n) :
    HasDerivAt (fun t => Q.pullGradient U t (P.orbitJet v)) (Q.orbitJet (P.orbitJet v)) 0 := by
  have lim : (2 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have a := (h.angular P inv).of_le lim
  have b := (h.angular Q inq).of_le lim
  have d := (h.angular (P.joint Q comm) (joint_image inv inq comm)).of_le lim
  simp_rw [joint_pull mu inv inq comm] at d
  have z (x) : Q.pullGradient U 0 x = x := by rw [Q.pullGradient_zero mu inq]; rfl
  apply DifferentiableAt.hasDerivAt
  refine mixed_orbit (Q.pullGradient U) z (Q.pullGradient_tendsto mu inq) a ?_ d
  simpa only [P.pullGradient_zero mu inv,ContinuousLinearMap.id_apply] using b

end AmbientShift
end PlasmaLean.Circular.Construction.Flow.Persist
