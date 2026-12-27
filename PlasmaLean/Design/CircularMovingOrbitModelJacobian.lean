/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitMatrixModel

/-! # Smooth graph coefficients in the regularity norm -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff



open scoped ContDiff


open scoped ShapeCoefficient


open AmbientShift


namespace Frequency


open GraphMetric BoundedContinuousFunction
open scoped ShapeCoefficient



variable {L V : Set Space} {P Q : AmbientShift}
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {J : Y →L[ℝ] ShapeCoefficient}

namespace MatrixModel
variable (m : MatrixModel L V P Q Y J)
include m


variable [CompleteSpace X]
  (D : X →ₗ[ℝ] (Space → Space))

/-- The differentiated displacement lifts continuously into the matrix model. -/
theorem jacobian (sm : ContDiff ℝ 15 (fun p : X × Space => D p.1 p.2))
    (fix : ∀ t x, x ∉ L → D t x = 0)
    (away : ∀ u x, x ∈ V → ContDiffAt ℝ ∞ (D u) x)
    (ep : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion P (D u) 19 j)))
    (eq : ∀ u, Summable (fun j : ℕ => ((2:ℝ)^j)^(2*18+1) *
      motionEnergy (shiftedMotion Q (D u) 19 j))) :
    ∃ A : X → Y, ContDiffAt ℝ 1 A 0 ∧ ∀ u x, J (A u) x = GraphMetric.jac D u x := by
  have cu (u : X) : ContDiff ℝ 15 (D u) := sm.comp (contDiff_const.prodMk contDiff_id)
  have du (u : X) := (cu u).differentiable (by norm_num)
  have d (u : X) (x : Space) :
      GraphMetric.jac D u x = ContinuousLinearMap.id ℝ Space + fderiv ℝ (D u) x := by
    change fderiv ℝ (id + D u) x = _
    rw [fderiv_add differentiableAt_id (du u x),fderiv_id]
  have cj := (jac_smooth D (sm.of_le (by norm_num))).continuous
  let F (x : Space) : X →ₗ[ℝ] EndSpace :=
    { toFun := fun u => fderiv ℝ (D u) x
      map_add' := fun u v => by rw [map_add,fderiv_add (du u x) (du v x)]
      map_smul' := fun r u => by rw [map_smul,fderiv_const_smul (du u x)]; rfl }
  have cf (x : Space) : Continuous (F x) := by
    have c : Continuous (fun u => GraphMetric.jac D u x) :=
      cj.comp (continuous_id.prodMk continuous_const)
    have e : (fun u => GraphMetric.jac D u x - ContinuousLinearMap.id ℝ Space) = ⇑(F x) := by
      funext u; rw [d,add_sub_cancel_left]; rfl
    rw [← e]; exact c.sub continuous_const
  let G (x : Space) : X →L[ℝ] EndSpace := ⟨F x,cf x⟩
  let R (x : Space) := (evalCLM ℝ x : ShapeCoefficient →L[ℝ] EndSpace).comp J
  have sep (y z : Y) (h : ∀ i, R i y = R i z) : y = z :=
    m.inj (BoundedContinuousFunction.ext h)
  obtain ⟨a,ha⟩ := m.unit
  have b (u : X) : ∃ y, ∀ i, R i y = G i u := by
    have c : Continuous (GraphMetric.jac D u) := cj.comp (continuous_const.prodMk continuous_id)
    have f (x : Space) (hx : x ∉ L) : GraphMetric.jac D u x = ContinuousLinearMap.id ℝ Space := by
      have z : (fun y => y + D u y) =ᶠ[𝓝 x] id := by
        filter_upwards [m.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
        simp [fix u y hy]
      rw [GraphMetric.jac,z.fderiv_eq,fderiv_id]
    obtain ⟨M,b⟩ := m.compact.exists_bound_of_continuousOn c.continuousOn
    have bd (x : Space) : ‖GraphMetric.jac D u x‖ ≤ max M ‖ContinuousLinearMap.id ℝ Space‖ := by
      by_cases hx : x ∈ L
      · exact (b x hx).trans (le_max_left _ _)
      rw [f x hx]
      exact le_max_right _ _
    let A := ofNormedAddCommGroup _ c _ bd
    obtain ⟨y,hy⟩ := (m.range A).mp
      ⟨ActiveField.of_graph D m.compact m.regular fix (cu u) (away u) (ep u) (fun _ => rfl),
       ActiveField.of_graph D m.compact m.regular fix (cu u) (away u) (eq u) (fun _ => rfl)⟩
    refine ⟨y - a,fun x => ?_⟩
    change J (y - a) x = fderiv ℝ (D u) x
    rw [map_sub,hy,ha]
    change GraphMetric.jac D u x - ContinuousLinearMap.id ℝ Space = _
    rw [d,add_sub_cancel_left]
  obtain ⟨T,h⟩ := Presented.observation G R sep b
  refine ⟨fun u => a + T u,contDiffAt_const.add T.contDiff.contDiffAt,fun u x => ?_⟩
  rw [map_add,ha,d]
  exact congrArg (ContinuousLinearMap.id ℝ Space + ·) (h u x)
