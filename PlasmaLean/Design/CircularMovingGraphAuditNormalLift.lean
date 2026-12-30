/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditLinearJet
public import PlasmaLean.Design.CircularMovingGraphNormalOrder
public import PlasmaLean.Design.CircularMovingGraphExtensionOrder

/-! # Linear normal displacements in prescribed collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Metric Harmonic Axis Fields CoilControl PhaseData SmoothBoundary
open Filter Topology MeasureTheory
open scoped RealInnerProductSpace Classical Topology

open Frequency Forms Contract
open scoped ContDiff
namespace LiftAudit

/-- The Fourier amplitudes have been multiplied by the order-19 weights.
The paper uses outward normals, hence the minus sign on the formal normal. -/
structure Extension (i : CurvedFace) (V : Set Space) where
  E : ScalarModes →ₗ[ℝ] (Space → Space)
  K : Set Space
  compact : IsCompact K
  inside : K ⊆ V
  fix : ∀ x y, y ∉ K → E x y = 0
  reg : ContDiff ℝ 15 (fun z : ScalarModes × Space => E z.1 z.2)
  trace : ∀ x q, E x (i.toTestFace.map q) = synthesis 19 x q • (-i.N q)

/-- Project a meridional extension onto the outward unit normal. The
gradient of the signed defining function realizes the requisite covector
and its negative the requisite vector, up to the face. -/
theorem normal_lift (i : CurvedFace) {V : Set Space} (op : IsOpen V)
    (inc : range i.toTestFace.map ⊆ V) (p : ∀ a u, 0 < i.R a u) :
    Nonempty (Extension i V) := by
  have off := disjoint_compl_left_iff_subset.mpr inc
  obtain ⟨D,K,c,a,g,f,t⟩ := i.graph_extension_order (n:=15) (s:=19)
    (by decide) le_rfl p op.isClosed_compl off
  obtain ⟨d,h,_,_,b⟩ := i.signed_defining_order (n:=16) (by decide) op.isClosed_compl off
  let N := _root_.gradient d
  have n : ContDiff ℝ 15 N :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.comp (h.fderiv_right (by norm_num))
  let F : ScalarModes →ₗ[ℝ] (Space → Space) :=
    { toFun := fun x y => ⟪D x y,N y⟫ • (-N y)
      map_add' := by intros; ext1; simp [inner_add_left,add_smul,add_comm]
      map_smul' := by intros; ext1; simp [real_inner_smul_left,mul_smul] }
  refine ⟨⟨F,K,c,disjoint_compl_left_iff_subset.mp a,?_,?_,?_⟩⟩
  · intro x y hy
    simp [F,f x y hy]
  · exact (g.inner ℝ (n.comp contDiff_snd)).smul (n.comp contDiff_snd).neg
  intro x q
  change ⟪D x (i.toTestFace.map q),_root_.gradient d (i.toTestFace.map q)⟫ •
      (-_root_.gradient d (i.toTestFace.map q)) = _
  rw [t,(b q).2,real_inner_smul_left,i.meridional_normal,mul_one]

theorem Extension.bound {i : CurvedFace} {V : Set Space} (a : Extension i V) :
    ∃ C > (0:ℝ), ∀ k ≤ 15, ∀ x y, ‖iteratedFDeriv ℝ k (a.E x) y‖ ≤ C * ‖x‖ :=
  uniform_bound (n:=15) a.reg a.compact a.fix

end LiftAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
