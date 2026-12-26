/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPulledEnergy
public import PlasmaLean.Design.CircularMovingShiftWork

/-! # Weak equations for the three pulled shape gradients -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Fields MeasureTheory Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace


variable {D U : Set Space} {φ : Space → ℝ} {i o : CurvedFace} {h k : AnglePoint → ℝ}

private theorem add_cell {u v : AnglePoint → ℝ} (cu : Continuous u) (cv : Continuous v) :
    cell (u+v) = cell u + cell v := by
  rw [cell_eq (cu.add cv),cell_eq cu,cell_eq cv]
  exact integral_add (cell_integrable cu) (cell_integrable cv)

/-- Integration by parts against an arbitrary scalar potential on a single face. -/
theorem ShapeTrace.test_work {B : Space → Space} {a : HarmonicSide D}
    (tr : ShapeTrace i B h a.Y) (c : ContDiff ℝ 1 φ) :
    (∫ q, flux i (φ • a.Y) q ∂cellMeasure) = -shapeWork i B h (gradient φ) := by
  rw [test_flux i a c,← neg_eq_iff_eq_neg]
  symm
  obtain ⟨u,v,cu,pu,cv,pv,cur,div⟩ := tr
  let w := φ ∘ i.toTestFace.map
  have cw : ContDiff ℝ 1 w := c.comp i.ak.contDiff
  have pw : Periodic w := by
    constructor
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
    · intro x y
      exact congrArg φ (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  have dw (q) (t : ℝ) : along t w q =
      ⟪gradient φ (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q (t,1)⟫ := by
    unfold along w
    rw [fderiv_comp q (c.differentiable one_ne_zero _)
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt),
      ContinuousLinearMap.comp_apply,inner_gradient_left]
  have e : (fun q => i.area q * h q * ⟪gradient φ (i.toTestFace.map q),B (i.toTestFace.map q)⟫) =
      u * along 1 w + v * along 0 w := by
    funext q
    rw [← real_inner_smul_right,cur,map_add,map_smul,map_smul,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    simp only [Pi.add_apply,Pi.mul_apply,dw]
  have ca {f : AnglePoint → ℝ} (cf : ContDiff ℝ 1 f) (t) : Continuous (along t f) :=
    (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [shapeWork,e,add_cell (cu.continuous.mul (ca cw 1)) (cv.continuous.mul (ca cw 0)),
    parts cu pu cw pw,parts cv pv cw pw,div,mul_comm _ (along 1 u + along 0 v),add_mul,
    add_cell ((ca cu 1).mul cw.continuous) ((ca cv 0).mul cw.continuous),neg_add]

namespace ShapeDerivative

private theorem test_div (mu : MeasurableSet U) (sub : U ⊆ D) (a : HarmonicSide D)
    (c : ContDiff ℝ 1 φ) :
    (∫ x in U, ⟪a.Y x,gradient φ x⟫) = ∫ x in U, fieldDiv (φ • a.Y) x := by
  apply setIntegral_congr_fun mu
  intro x hx
  change ⟪a.Y x,gradient φ x⟫ = fieldDiv (fun y => φ y • a.Y y) x
  rw [fieldDiv_smul (c.differentiable one_ne_zero x) (a.cy.differentiable one_ne_zero x),
    a.harm x (sub hx),mul_zero,add_zero,QSRank.along,real_inner_comm,inner_gradient_left]

theorem core_measurable (i : CurvedFace) : MeasurableSet (core i.R i.z) :=
  (i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _).measurableSet

theorem shell_measurable (i o : CurvedFace) : MeasurableSet (core o.R o.z \ core i.R i.z) :=
  (core_measurable o).diff (core_measurable i)

theorem shell_subset (i o : CurvedFace) :
    core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) \ core i.R i.z :=
  fun _ m => ⟨subset_closure m.1,m.2⟩

variable (a : ShapeDerivative i o h k)

theorem inner_finite (ci : IsCompact (closure (core i.R i.z))) :
    MemLp a.innerSide.Y 2 (volume.restrict (core i.R i.z)) :=
  (memLp_two_iff_integrable_sq_norm a.innerSide.cy.continuous.aestronglyMeasurable).2
    ((a.innerSide.cy.continuous.norm.pow 2).continuousOn.integrableOn_compact ci
      |>.mono_set subset_closure)

theorem shell_finite (co : IsCompact (closure (core o.R o.z))) :
    MemLp a.shell.Y 2 (volume.restrict (core o.R o.z \ core i.R i.z)) :=
  (memLp_two_iff_integrable_sq_norm a.shell.cy.continuous.aestronglyMeasurable).2
    ((a.shell.cy.continuous.norm.pow 2).continuousOn.integrableOn_compact co
      |>.mono_set (fun _ m => subset_closure m.1))

/-- Weak Neumann equation on the inner core. -/
theorem inner_test (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (c : ContDiff ℝ 1 φ) :
    (∫ x in core i.R i.z, ⟪a.innerSide.Y x,gradient φ x⟫) = shapeWork i i.X h (gradient φ) := by
  rw [test_div (core_measurable i) subset_closure a.innerSide c,
    core_gauss i oi axis ci (show ContDiff ℝ 1 (φ • a.innerSide.Y) from c.smul a.innerSide.cy),
    a.innerTrace.test_work c,neg_neg]

/-- Weak Neumann equation on the shell. The two faces have opposite signs. -/
theorem shell_test (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z) (c : ContDiff ℝ 1 φ) :
    (∫ x in core o.R o.z \ core i.R i.z, ⟪a.shell.Y x,gradient φ x⟫) =
      shapeWork o o.X k (gradient φ) - shapeWork i i.Y h (gradient φ) := by
  rw [test_div (shell_measurable i o) (shell_subset i o) a.shell c,
    shell_gauss i o oi oo ci co axis nest (show ContDiff ℝ 1 (φ • a.shell.Y) from c.smul a.shell.cy),
    a.first.test_work c,a.second.test_work c]
  ring

/-- Weak Neumann equation on the exterior for compact tests. -/
theorem outside_test (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z))) (c : ContDiff ℝ 1 φ) (kf : HasCompactSupport φ) :
    (∫ x in (core o.R o.z)ᶜ, ⟪a.outside.Y x,gradient φ x⟫) = -shapeWork o o.Y k (gradient φ) := by
  rw [test_div (core_measurable o).compl (Set.Subset.refl _) a.outside c,
    exterior_gauss o oo axis co (show ContDiff ℝ 1 (φ • a.outside.Y) from c.smul a.outside.cy)
      kf.smul_right,a.outerTrace.test_work c]

/-- Pulled interior shape response on a fixed reference domain. -/
def pulledInner (P : AmbientShift) (t : ℝ) (ci : IsCompact (closure (core i.R i.z))) :=
  P.pulledEnergy t (core_measurable i) subset_closure a.innerSide (a.inner_finite ci)

/-- Pulled shell response on a fixed reference domain. -/
def pulledShell (P : AmbientShift) (t : ℝ) (co : IsCompact (closure (core o.R o.z))) :=
  P.pulledEnergy t (shell_measurable i o) (shell_subset i o) a.shell (a.shell_finite co)

/-- Pulled exterior response on a fixed reference domain. -/
def pulledOutside (P : AmbientShift) (t : ℝ) :=
  P.pulledEnergy t (core_measurable o).compl (Set.Subset.refl _) a.outside a.finite

variable {P : AmbientShift} {e f : AnglePoint} {t : ℝ}

private theorem move_test (c : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ)
    (P : AmbientShift) (t : ℝ) : ContDiff ℝ 1 (φ ∘ P.move (-t)) :=
  (P.inverse_test t c kf).1.of_le (by norm_num)

private theorem transport (hi : P.Translates i e) (ph : Periodic h) (B : Space → Space)
    (t : ℝ) (c : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ) :
    shapeWork i B (fun q => h (q-t • e)) (gradient (φ ∘ P.move (-t))) =
      shapeWork i (P.transported i B t) h (gradient φ) := by
  have h' := hi.shapeWork_transport t B ph ((move_test c kf P t).differentiable one_ne_zero)
  rw [show (φ ∘ P.move (-t)) ∘ P.move t = φ from funext fun x => congrArg φ (P.inverse t x)] at h'
  exact h'

/-- The pulled interior weak equation has fixed height and transported field. -/
theorem pulled_inner_test (a : ShapeDerivative i o (fun q => h (q-t • e)) k)
    (hi : P.Translates i e) (ph : Periodic h)
    (oi : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (c : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ) :
    ⟪P.metricOperator (core i.R i.z) t (a.pulledInner P t ci),testGradient _ c kf⟫ =
      shapeWork i (P.transported i i.X t) h (gradient φ) := by
  rw [pulledInner,P.pulledEnergy_test t _ (hi.core_image t),
    a.inner_test oi axis ci (move_test c kf P t),transport hi ph _ t c kf]

/-- The pulled shell equation contains the transported work of both interfaces. -/
theorem pulled_shell_test (a : ShapeDerivative i o (fun q => h (q-t • e)) (fun q => k (q-t • f)))
    (hi : P.Translates i e) (ho : P.Translates o f) (ph : Periodic h) (pk : Periodic k)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (c : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ) :
    ⟪P.metricOperator (core o.R o.z \ core i.R i.z) t (a.pulledShell P t co),testGradient _ c kf⟫ =
      shapeWork o (P.transported o o.X t) k (gradient φ) -
      shapeWork i (P.transported i i.Y t) h (gradient φ) := by
  rw [pulledShell,P.pulledEnergy_test t _ (hi.shell_image ho t),
    a.shell_test oi oo axis ci co nest (move_test c kf P t),transport ho pk _ t c kf,
    transport hi ph _ t c kf]

/-- Exterior load after angular translation against compactly supported tests. -/
theorem pulled_outside_test (a : ShapeDerivative i o h (fun q => k (q-t • f)))
    (ho : P.Translates o f) (pk : Periodic k)
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (co : IsCompact (closure (core o.R o.z))) (c : ContDiff ℝ 2 φ) (kf : HasCompactSupport φ) :
    ⟪P.metricOperator (core o.R o.z)ᶜ t (a.pulledOutside P t),testGradient _ c kf⟫ =
      -shapeWork o (P.transported o o.Y t) k (gradient φ) := by
  rw [pulledOutside,P.pulledEnergy_test t _ (ho.exterior_image t),
    a.outside_test oo axis co (move_test c kf P t) (P.inverse_test t c kf).2,transport ho pk _ t c kf]

/-- The sum of the three metric pairings recovers the physical magnetic energy. -/
theorem pulled_magnetic {g l : AnglePoint → ℝ} (b : ShapeDerivative i o g l)
    (hi : P.Translates i e) (ho : P.Translates o f) (t : ℝ)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z))) :
    a.magnetic b =
      ⟪P.metricOperator (core i.R i.z) t (a.pulledInner P t ci),b.pulledInner P t ci⟫ +
      ⟪P.metricOperator (core o.R o.z \ core i.R i.z) t (a.pulledShell P t co),b.pulledShell P t co⟫ +
      ⟪P.metricOperator (core o.R o.z)ᶜ t (a.pulledOutside P t),b.pulledOutside P t⟫ := by
  unfold magnetic pulledInner pulledShell pulledOutside
  rw [P.pulledEnergy_pair t _ (hi.core_image t),P.pulledEnergy_pair t _ (hi.shell_image ho t),
    P.pulledEnergy_pair t _ (ho.exterior_image t)]

end ShapeDerivative
end PlasmaLean.Circular.CoilControl.SmoothBoundary
