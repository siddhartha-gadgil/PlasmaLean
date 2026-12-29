/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAxisAuditPrepare
public import PlasmaLean.Design.CircularMovingGraphAxisAuditPeriod

/-! # The straight slope with positive azimuthal speed -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.AxisAudit

open CoilControl SmoothBoundary
open scoped Classical

open Fields.VacuumBoozer
open scoped RealInnerProductSpace


/-- The scalar in the straight-coordinate equation is the signed angular
speed, measured per unit of physical time. -/
def Straight (B : Space → Space) (R z : ℝ → ℝ → ℝ) (ι : ℝ) : Prop :=
  ∀ a u : ℝ, let S := torusMap R z
    let c := speed B (S (a,u))
    0 < c ∧ B (S (a,u)) = c • fderiv ℝ S (a,u) (ι,1)

theorem straight {B : Space → Space} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
    (h : FieldTorus B R z ι) (an : AnalyticOnNhd ℝ (torusMap R z) univ)
    (pos : ∀ x ∈ range (torusMap R z), 0 < speed B x) : Straight B R z ι := by
  intro a u S c
  have pc : 0 < c := pos _ (mem_range_self _)
  refine ⟨pc,?_⟩
  have dl : HasDerivAt (fun t : ℝ => (a+t*ι,u+t)) (ι,1) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ι).const_add a).prodMk
      ((hasDerivAt_id' (0:ℝ)).const_add u)
  have dd := (an (a,u) (mem_univ _)).differentiableAt.hasFDerivAt
  have dx := (show HasFDerivAt S (fderiv ℝ S (a,u)) ((fun t : ℝ => (a+t*ι,u+t)) 0)
    from by simpa [S] using dd).comp_hasDerivAt (0:ℝ) dl
  have dy := arc_deriv h a u 0
  rw [arc_zero] at dy
  have eq : fderiv ℝ S (a,u) (ι,1) = c⁻¹ • B (S (a,u)) := dx.unique dy
  rw [eq,smul_inv_smul₀ pc.ne']

/-- A single tolerance works for the whole reference circle and all
perturbations in a tube around it. -/
theorem speed_buffer {P : Poly} (hh : IsHarmonic P) (hp : Seed.Fits P)
    {l : ℝ} (pl : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space, infDist x mirrorAxis < δ →
      ∀ y : Space, ‖y - (l • target P) x‖ < δ → 0 < ⟪toroidal x,y⟫ := by
  let M := mirrorAxis ×ˢ ({0} : Set Space)
  let W : Set (Space × Space) := {p | p.1 ∈ domain ∧
    0 < ⟪toroidal p.1, p.2 + (l • target P) p.1⟫}
  have vac := amplitude_vacuum hh l
  have op : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hs⟩
    have tf := toroidal_vacuum.contDiffOn.continuousOn.continuousAt
      (toroidal_vacuum.isOpen.mem_nhds hx)
    have bf := vac.contDiffOn.continuousOn.continuousAt (vac.isOpen.mem_nhds hx)
    have cf := tf.comp (continuous_fst.continuousAt (x := x))
    have cb := bf.comp (continuous_fst.continuousAt (x := x))
    exact inter_mem (continuous_fst.continuousAt.preimage_mem_nhds
      (vac.isOpen.mem_nhds hx))
      ((cf.inner (continuous_snd.continuousAt.add cb)).eventually (lt_mem_nhds hs))
  have sub : M ⊆ W := by
    rintro ⟨x,y⟩ ⟨⟨t,_,rfl⟩,(rfl : y = 0)⟩
    have nt : ‖tangent t‖ = 1 := by
      have sq : ‖tangent t‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three,tangent,coordVec,sin_sq_add_cos_sq]
      nlinarith [norm_nonneg (tangent t)]
    have et : toroidal (circle t) = tangent t := by
      ext i
      fin_cases i <;> simp [toroidal,winv,r2,circle,coordVec,tangent,cos_sq_add_sin_sq]
    refine ⟨circle_mem t,?_⟩
    change 0 < ⟪toroidal (circle t), (0:Space)+(l • target P) (circle t)⟫
    rw [zero_add,et,Pi.smul_apply,axis_field hp,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,nt]
    exact mul_pos pl (mul_pos (by linarith [cos_le_one t]) (by norm_num))
  obtain ⟨δ,pδ,hδ⟩ := (mirrorAxis_compact.prod (isCompact_singleton (x := (0 : Space)))).exists_thickening_subset_open op sub
  refine ⟨δ,pδ,?_⟩
  intro x hx y hy
  obtain ⟨z,hz,dz⟩ := mem_thickening_iff.mp
    ((mem_thickening_iff_infDist_lt mirrorAxis_nonempty).mpr hx)
  have e : (x,y - (l • target P) x) ∈ thickening δ M := by
    refine mem_thickening_iff.mpr ⟨(z,0),⟨hz,rfl⟩,?_⟩
    rw [Prod.dist_eq,dist_zero_right]
    exact max_lt dz hy
  have a := (hδ e).2
  simpa only [sub_add_cancel] using a

end Persist.GraphMetric.AxisAudit
end PlasmaLean.Circular.Construction.Flow
