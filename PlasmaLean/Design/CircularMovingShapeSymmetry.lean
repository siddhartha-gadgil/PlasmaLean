/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSheetGauss

/-! # Reciprocity for the three harmonic shape corrections -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum
open scoped RealInnerProductSpace

variable {D : Set Space}

def greenTrace (i : CurvedFace) (a b : HarmonicSide D) : ℝ :=
  cell ((a.u ∘ i.toTestFace.map) * flux i b.Y)

theorem green_skew (i : CurvedFace) (a b : HarmonicSide D) :
    (∫ q, flux i (a.pairFlux b) q ∂cellMeasure) = greenTrace i a b - greenTrace i b a := by
  have c (u v : HarmonicSide D) : Continuous ((u.u ∘ i.toTestFace.map) * flux i v.Y) :=
    (u.cu.continuous.comp i.ak.continuous).mul (flux_cont i v.cy.continuous)
  rw [greenTrace,greenTrace,cell_eq (c a b),cell_eq (c b a),
    ← integral_sub (cell_integrable (c a b)) (cell_integrable (c b a))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,HarmonicSide.pairFlux,
    inner_sub_left,real_inner_smul_left]
  ring

private theorem integral_pair_zero {U : Set Space} (meas : MeasurableSet U) (sub : U ⊆ D)
    (a b : HarmonicSide D) :
    (∫ x in U, fieldDiv (a.pairFlux b) x) = 0 := by
  rw [← setIntegral_congr_fun meas (f := fun _ => (0:ℝ))
    (show EqOn (fun _ => 0) (fieldDiv (a.pairFlux b)) U from fun x hx =>
      (a.pair_div b x (sub hx)).symm)]
  simp

theorem core_reciprocal (i : CurvedFace) (oi : i.Outward (core i.R i.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (a b : HarmonicSide (closure (core i.R i.z))) :
    greenTrace i a b = greenTrace i b a := by
  have op : IsOpen (core i.R i.z) :=
    i.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have h := core_gauss i oi axis ci (a.pair_reg b)
  rw [integral_pair_zero op.measurableSet subset_closure, green_skew] at h
  linarith

theorem shell_reciprocal (i o : CurvedFace) (oi : i.Outward (core i.R i.z))
    (oo : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core i.R i.z)
    (ci : IsCompact (closure (core i.R i.z))) (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (a b : HarmonicSide (closure (core o.R o.z) \ core i.R i.z)) :
    greenTrace i a b - greenTrace o a b = greenTrace i b a - greenTrace o b a := by
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have h := shell_gauss i o oi oo ci co axis nest (a.pair_reg b)
  have sub : core o.R o.z \ core i.R i.z ⊆ closure (core o.R o.z) \ core i.R i.z :=
    fun _ hx => ⟨subset_closure hx.1,hx.2⟩
  rw [integral_pair_zero ((op o).measurableSet.diff (op i).measurableSet) sub,
    green_skew,green_skew] at h
  linarith

/-- Pressure variation due to the Eulerian field derivative on one side of a face. -/
def shapeWork (i : CurvedFace) (B : Space → Space) (h : AnglePoint → ℝ) (Y : Space → Space) :=
  cell (fun q => i.area q * h q * ⟪Y (i.toTestFace.map q),B (i.toTestFace.map q)⟫)

/-- The differentiated tangency condition in chart coordinates. The two coefficients
are the area-weighted tangential current in the basis (1,1), (0,1), so their
directional derivatives add up to its divergence. -/
def ShapeTrace (i : CurvedFace) (B : Space → Space) (h : AnglePoint → ℝ) (Y : Space → Space) :=
  ∃ u v : AnglePoint → ℝ, ContDiff ℝ 1 u ∧ Periodic u ∧ ContDiff ℝ 1 v ∧ Periodic v ∧
    (∀ q, (i.area q * h q) • B (i.toTestFace.map q) =
      fderiv ℝ i.toTestFace.map q (u q • (1,1) + v q • (0,1))) ∧
    flux i Y = along 1 u + along 0 v

private theorem cell_sum {u v : AnglePoint → ℝ} (cu : Continuous u) (cv : Continuous v) :
    cell (u+v) = cell u + cell v := by
  rw [cell_eq (cu.add cv),cell_eq cu,cell_eq cv]
  exact integral_add (cell_integrable cu) (cell_integrable cv)

theorem ShapeTrace.work {i : CurvedFace} {B : Space → Space} {h : AnglePoint → ℝ}
    {a : HarmonicSide D} (tr : ShapeTrace i B h a.Y) (b : HarmonicSide D)
    (inc : range i.toTestFace.map ⊆ D) :
    shapeWork i B h b.Y = -greenTrace i b a := by
  obtain ⟨u,v,cu,pu,cv,pv,cur,div⟩ := tr
  let w := b.u ∘ i.toTestFace.map
  have cw : ContDiff ℝ 1 w := b.cu.comp i.ak.contDiff
  have pw : Periodic w := by
    constructor
    · intro x y
      exact congrArg b.u (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_θ (x,y))
    · intro x y
      exact congrArg b.u (by simpa [TestFace.map] using i.emb.periodicTorus.torusMap_add_φ (x,y))
  have dw (q) (t : ℝ) : along t w q =
      ⟪b.Y (i.toTestFace.map q), fderiv ℝ i.toTestFace.map q (t,1)⟫ := by
    unfold along w
    rw [fderiv_comp q (b.cu.differentiable one_ne_zero _)
      (show DifferentiableAt ℝ i.toTestFace.map q from (i.ak q trivial).differentiableAt),ContinuousLinearMap.comp_apply,b.grad _ (inc (mem_range_self _))]
  have e : (fun q => i.area q * h q * ⟪b.Y (i.toTestFace.map q),B (i.toTestFace.map q)⟫) =
      u * along 1 w + v * along 0 w := by
    funext q
    rw [← real_inner_smul_right,cur,map_add,map_smul,map_smul,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    simp only [Pi.add_apply,Pi.mul_apply,dw]
  have ca {f : AnglePoint → ℝ} (cf : ContDiff ℝ 1 f) (t) : Continuous (along t f) :=
    (cf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [shapeWork,e,cell_sum (cu.continuous.mul (ca cw 1)) (cv.continuous.mul (ca cw 0)),
    parts cu pu cw pw,parts cv pv cw pw,greenTrace,div,mul_comm _ (along 1 u + along 0 v),add_mul,
    cell_sum ((ca cu 1).mul cw.continuous) ((ca cv 0).mul cw.continuous),neg_add]

end PlasmaLean.Circular.CoilControl.SmoothBoundary
