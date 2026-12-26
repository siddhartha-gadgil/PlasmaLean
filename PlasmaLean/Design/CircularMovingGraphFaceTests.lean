/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphStack
public import PlasmaLean.Design.CircularMovingPairingTest

/-! # Recovering pointwise normal traces from the weak equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace ContDiff

variable {D K : Set Space} {φ : Space → ℝ} {i o : CurvedFace} {h : AnglePoint → ℝ}

theorem face_tests {r : AnglePoint → ℝ} (cr : Continuous r) (pr : Periodic r)
    (ck : IsClosed K) (off : Disjoint (range i.toTestFace.map) K)
    (van : ∀ φ : Space → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → EqOn φ 0 K →
      (∫ q, φ (i.toTestFace.map q) * r q ∂cellMeasure) = 0) : r = 0 := by
  apply weightedRow_test i cr pr
  intro g cg pg
  have ca : ContDiff ℝ 2 i.area := i.area_smooth
  have c : ContDiff ℝ 2 (i.area * g) := ca.mul (cg.of_le (by simp))
  have p : Periodic (i.area * g) := by
    constructor
    · intro x y
      simp [i.area_periodic.first,pg.first]
    · intro x y
      simp [i.area_periodic.second,pg.second]
  obtain ⟨f,cf,ef⟩ := i.face_extension c (i.descends p.first p.second)
  have cp : IsCompact (range i.toTestFace.map) := i.emb.periodicTorus.isCompact_range_torusMap
  obtain ⟨a,ca,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 2)
    ck.isOpen_compl cp.isClosed (disjoint_left.mp off)
  obtain ⟨F,cF,kF,eF⟩ := CurvedFace.cut_regular cp isOpen_univ (subset_univ _) le_rfl cf.contDiffOn
  have z : EqOn (a * F) 0 K := by
    intro x hx
    have n : x ∉ Function.support a := by rw [supp]; exact not_not.mpr hx
    simp [Function.notMem_support.mp n]
  rw [← van (a * F) ((show ContDiff ℝ 2 a by simpa using ca).mul cF) kF.mul_left z]
  apply integral_congr_ae
  filter_upwards with q
  rw [Pi.mul_apply,(one _).mp (mem_range_self q),one_mul,
    (eF _ (mem_range_self q)).self_of_nhds,ef]
  rfl

end PlasmaLean.Circular.CoilControl.SmoothBoundary
