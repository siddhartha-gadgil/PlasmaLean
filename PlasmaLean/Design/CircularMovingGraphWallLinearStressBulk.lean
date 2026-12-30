/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressMomentum

/-! # A strong bulk equation detected by interior tests -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit


variable {D : Set Space} {B Z V : Space → Space} {μ τ ρ : ℝ}
variable {Q w : ShellL2 D} {d : L2box D ℝ}

theorem compact_div (cp : IsCompact (closure D)) (c : ContDiff ℝ 1 Z) (s : tsupport Z ⊆ D) :
    (∫ x in D, fieldDiv Z x) = 0 := by
  have k : HasCompactSupport Z := cp.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => fieldDiv_vanish (isClosed_tsupport Z)
      (fun z hz => image_eq_zero_of_notMem_tsupport hz) x (mt (@s x) hx)),
    integral_fieldDiv_eq_zero c k]

theorem work_support (A : Regular Q d) (Z : Space → Space) (μ τ : ℝ) (V : Space → Space) :
    tsupport (workField Z A.q A.div μ τ V) ⊆ tsupport V := by
  apply closure_mono
  intro x h n
  apply h
  simp [workField,show V x = 0 from n,cross,crossProduct]

/-- If the momentum equation holds the work is a pure spatial divergence. -/
theorem boundary_work (s : WallPath.Side D B) (e : Extension D B Z)
    (A : Regular Q d) (h : Momentum B A w μ τ ρ) (c : ContDiff ℝ 1 V) :
    weakWork B Q d w μ τ ρ V = ∫ x in D, fieldDiv (workField Z A.q A.div μ τ V) x := by
  rw [testing s e A w μ τ ρ c,sub_eq_self]
  apply integral_eq_zero_of_ae
  filter_upwards [h] with x hx
  rw [defect,hx,inner_zero_left,Pi.zero_apply]

theorem momentum (s : WallPath.Side D B) (ae : ∀ᵐ x ∂volume.restrict D, x ∈ interior D)
    (A : Regular Q d)
    (h : ∀ V, ContDiff ℝ 1 V → tsupport V ⊆ interior D → weakWork B Q d w μ τ ρ V = 0) :
    Momentum B A w μ τ ρ := by
  obtain ⟨Z,e⟩ := extend s
  have m := defect_mem s A w μ τ ρ
  have z : m.toLp _ = 0 := by
    apply test_zero s.cp ae
    intro V c t
    have a := h V c t
    rw [testing s e A w μ τ ρ c,compact_div s.cp (work_cont e.smooth A.magnetic A.smooth c)
      ((work_support A Z μ τ V).trans (t.trans interior_subset)),zero_sub,neg_eq_zero] at a
    refine Eq.trans (integral_congr_ae ?_) a
    filter_upwards [m.coeFn_toLp] with y eq
    rw [eq]
  have eq := m.coeFn_toLp
  rw [z] at eq
  exact eq.symm.trans (Lp.coeFn_zero _ _ _)

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
