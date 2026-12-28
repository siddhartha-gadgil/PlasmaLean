/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellIntegral

/-! # Transfer of the line balance to a spatial scalar identity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}
variable {F : ℝ × ℝ → ℝ × Space} {G : ℝ × ℝ → ℝ}

local instance : SFinite (Planar.slab T) := by unfold Planar.slab; infer_instance

def transverse (F : ℝ × ℝ → ℝ × Space) (z : ℝ × ℝ) : ℝ × Space :=
  (0,stack (lateral (F z).2) 0)

theorem transverse_regular (u : Regular T F) : Regular T (transverse F) := by
  have a : Continuous lateral :=
    (WithLp.continuous_fst ..).comp Lateral.split.continuous
  have j : Continuous (fun v : Tangent => stack v 0) :=
    Lateral.split.symm.continuous.comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ Tangent ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const))
  exact u.comp (g := fun y => ((0:ℝ),stack (lateral y.2) 0))
    (continuous_const.prodMk (j.comp (a.comp continuous_snd)))

theorem side_full (k : IsCompact D) (h : Compact T D φ)
    (u : Regular T F) :
    (∫ y, full c φ (transverse F) 0 y ∂strip T) = 0 := by
  have i := integrable c k h (transverse_regular u) (Regular.constant T (0:ℝ))
  have j := (cylinder_preserving c T).symm (cylinder c)
  have m : Integrable (fun x => full c φ (transverse F) 0 ((cylinder c).symm x))
      (volume.prod (Planar.slab T)) := j.integrable_comp_of_integrable i
  rw [← j.integral_comp' (full c φ (transverse F) 0),
    integral_prod_symm _ m]
  apply integral_eq_zero_of_ae
  filter_upwards [Line.slab_interior T] with z hz
  simp only [cylinder_inv,full,transverse,run,axial_point,Pi.zero_apply,mul_zero,add_zero]
  exact (side_cancel c k h (Ioo_subset_Icc_self hz) z.2 (lateral (F z).2)).2

def bill (F : ℝ × ℝ → ℝ × Space) (G : ℝ × ℝ → ℝ)
    (ψ a b : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  a z.1 z.2 * (F z).1 + b z.1 z.2 * (F z).2 2 + ψ z.1 z.2 * G z

theorem reduction (k : IsCompact D) (h : Compact T D φ)
    (u : Regular T F) (v : Regular T G) :
    (∫ x, full c φ F G x ∂strip T) =
      ∫ w, ∫ z, bill F G (slice c φ w) (diff c φ w (1,0))
        (diff c φ w (0,normVec c)) z ∂Planar.slab T := by
  have i := integrable c k h u v
  have j : Integrable (full c φ (transverse F) 0) (strip T) :=
    integrable c k h (transverse_regular u) (Regular.constant T (0:ℝ))
  calc
    _ = ∫ x, (full c φ F G - full c φ (transverse F) 0) x ∂strip T := by
      simp only [Pi.sub_apply,integral_sub i j,side_full c k h u,sub_zero]
    _ = _ := by
      rw [cylinder_integral c (i.sub j)]
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with z
      simp only [Pi.sub_apply,full,transverse,run,axial_point,Pi.zero_apply,mul_zero,add_zero]
      rw [differential_split c φ z w (F z).1 (F z).2]
      change _ + _ + _ + _ - fderiv ℝ φ _ (0,side c (lateral (F z).2)) = _
      unfold bill slice
      ring

def Tested (T : ℝ) (F : ℝ × ℝ → ℝ × Space) (G : ℝ × ℝ → ℝ)
    (A U : ℝ → ℝ) :=
  ∀ ψ a b, Line.Partials ψ a b → Line.Window T ψ → ContDiff ℝ 1 (Function.uncurry b) →
    Line.Balance T (bill F G ψ a b) (fun z => ψ T z * U z - ψ 0 z * A z)

theorem transfer {A U : ℝ → ℝ} (p : 0 ≤ T)
    (k : IsCompact D) (h : Compact T D φ) (u : Regular T F) (v : Regular T G)
    (a : Line.Bounded A) (b : Line.Bounded U)
    (l : Tested T F G A U) :
    (∫ x, φ (T,x) * U (c.axial x)) - (∫ x, φ (0,x) * A (c.axial x)) =
      ∫ y, full c φ F G y ∂strip T := by
  have i := int_face c k h (right_mem_Icc.mpr p) b
  have j := int_face c k h (left_mem_Icc.mpr p) a
  have g : Integrable (fun x => φ (T,x)*U (c.axial x) - φ (0,x)*A (c.axial x)) := i.sub j
  rw [← integral_sub i j,frame_integral c g,reduction c k h u v]
  apply integral_congr_ae
  filter_upwards with w
  rw [(l _ _ _ (partials c h w) (window c k h w) (diff_smooth c h w _)).eq]
  simp only [axial_point,slice]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
