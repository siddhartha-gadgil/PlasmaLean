/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAlgebraTrace

/-! # The exterior Green energy identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.SmoothBoundary
open Set Filter Topology Fields MeasureTheory Real Forms Construction.Flow
open Construction.Flow.Persist Axis Construction.Flow.PhaseData Vacuum Fields.QSRank
open scoped RealInnerProductSpace


private theorem product_bound {D : Set Space} (a c : Potential D)
    {x : Space} (hx : x ∈ D) (v : Space) :
    ‖fderiv ℝ (a.scale c) x (a.u x • v)‖ ≤
      a.scale c x * (2 * (‖a.Y x‖ * ‖v‖ + ‖c.Y x‖ * ‖v‖)) := by
  have h := ((a.cu.differentiable one_ne_zero x).hasFDerivAt.pow 2).add
    ((c.cu.differentiable one_ne_zero x).hasFDerivAt.pow 2)
  have e : fderiv ℝ (a.scale c) x (a.u x • v) =
      (2*a.u x*a.u x) * ⟪a.Y x,v⟫ + (2*a.u x*c.u x) * ⟪c.Y x,v⟫ := by
    have eq : fderiv ℝ (a.scale c) x = _ := h.fderiv
    rw [eq]
    simp [smul_apply,a.grad x hx,c.grad x hx,two_mul]
    ring
  have hu : ‖2*a.u x*a.u x‖ ≤ 2*a.scale c x := by
    rw [Real.norm_eq_abs,abs_le]
    unfold Potential.scale
    constructor <;> nlinarith [sq_nonneg (a.u x),sq_nonneg (c.u x)]
  have hc : ‖2*a.u x*c.u x‖ ≤ 2*a.scale c x := by
    rw [Real.norm_eq_abs,abs_le]
    unfold Potential.scale
    constructor <;> nlinarith [sq_nonneg (a.u x+c.u x),sq_nonneg (a.u x-c.u x)]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul (2*a.u x*a.u x),norm_mul (2*a.u x*c.u x),← mul_assoc,mul_comm (a.scale c x),mul_add]
  exact add_le_add (mul_le_mul hu (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans hu))
    (mul_le_mul hc (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans hc))

/-- The regularized positive pole in the cutoff keeps it nondegenerate at zeros
of the potential. The oriented face normal points into the core. -/
theorem exterior_energy (o : CurvedFace)
    (out : o.Outward (core o.R o.z)) (axis : circle 0 ∈ core o.R o.z)
    (cp : IsCompact (closure (core o.R o.z)))
    (a b : HarmonicSide (core o.R o.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core o.R o.z)ᶜ))
    (mb : MemLp b.Y 2 (volume.restrict (core o.R o.z)ᶜ)) :
    (∫ x in (core o.R o.z)ᶜ, ⟪a.Y x,b.Y x⟫) = greenTrace o a b := by
  let D := (core o.R o.z)ᶜ
  let c := Newtonian.pole D 0 one_pos
  have mc := (Newtonian.pole_memLp D 0 one_pos).restrict D
  have cs : ContDiff ℝ 1 (a.potential.scale c) := (a.cu.pow 2).add (c.cu.pow 2)
  have dec : Tendsto (a.potential.scale c) (cocompact Space) (𝓝 0) := by
    unfold Potential.scale
    simpa using (a.potential.decay.pow 2).add (c.decay.pow 2)
  have ps (x) : 0 < a.potential.scale c x :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (Newtonian.pole_pos D 0 one_pos x))
  let Y := fun x => a.u x • b.Y x
  have e (x) (hx : x ∈ D) : fieldDiv Y x = ⟪a.Y x,b.Y x⟫ := by
    unfold Y
    rw [fieldDiv_smul (a.cu.differentiable one_ne_zero x)
      (b.cy.differentiable one_ne_zero x),b.harm x hx,mul_zero,add_zero,QSRank.along,a.grad x hx]
  have im : IntegrableOn (fun x => 2 * (‖a.Y x‖ * ‖b.Y x‖ + ‖c.Y x‖ * ‖b.Y x‖)) D :=
    ((ma.norm.integrable_mul mb.norm).add (mc.norm.integrable_mul mb.norm)).const_mul (2:ℝ)
  have op : IsOpen (core o.R o.z) :=
    o.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have cy : ContDiff ℝ 1 Y := a.cu.smul b.cy
  have ig : IntegrableOn (fieldDiv Y) D := by
    apply (ma.norm.integrable_mul mb.norm).mono' (continuous_fieldDiv cy).aestronglyMeasurable
    filter_upwards [ae_restrict_mem op.measurableSet.compl] with x hx
    rw [e x hx]
    exact norm_inner_le_norm _ _
  have h := decay_source o out axis cp cy ig cs dec ps (fun _ => by positivity) im
    (fun x hx => product_bound a.potential c hx (b.Y x))
  rw [← setIntegral_congr_fun op.measurableSet.compl (show EqOn (fieldDiv Y)
    (fun x => ⟪a.Y x,b.Y x⟫) D from fun x hx => e x hx),← h,greenTrace,
    cell_eq (v := (a.u ∘ o.toTestFace.map) * flux o b.Y) ((a.cu.continuous.comp o.ak.continuous).mul (flux_cont o b.cy.continuous))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Y,real_inner_smul_left,Function.comp_apply,Pi.mul_apply]
  ring

end PlasmaLean.Circular.CoilControl.SmoothBoundary
