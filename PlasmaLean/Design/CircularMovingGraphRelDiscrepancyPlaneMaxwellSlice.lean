/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyPlaneMaxwellCylinder

/-! # Smooth tests along tilted normal lines -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Column Column.Change Column.Sheet Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open Cone (Tangent)
open scoped RealInnerProductSpace ContDiff ENNReal

variable (c : Coordinates) {T : ℝ} {D : Set Space} {φ : ℝ × Space → ℝ}

def matrix : (Tangent × ℝ) →L[ℝ] Space :=
  c.O.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Lateral.split.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ Tangent ℝ).symm.toContinuousLinearMap)

def normVec := matrix c (0,1)

theorem point_line (v : Tangent) (z : ℝ) :
    c.point v z = c.point v 0 + z • normVec c := by
  change matrix c (v,z) + c.origin = matrix c (v,0) + c.origin + z • matrix c (0,1)
  rw [add_right_comm,← map_smul,← map_add]
  simp

theorem normal_displacement (w : Space) :
    w 2 • normVec c + matrix c (lateral w,0) = c.O.symm w := by
  rw [normVec,← map_smul,← map_add]
  have e : w 2 • ((0,1) : Tangent × ℝ) + (lateral w,0) = (lateral w,w 2) := by simp
  rw [e]
  change c.O.symm (stack (lateral w) (w 2)) = _
  rw [stack_lateral]

theorem in_bounds (k : IsCompact D) :
    ∃ R : ℝ, ∀ v z, c.point v z ∈ D → ‖v‖ ≤ R ∧ |z| ≤ R := by
  obtain ⟨R,h⟩ := k.exists_bound_of_continuousOn
    (f := fun x => x-c.origin) (continuous_id.sub continuous_const).continuousOn
  refine ⟨R,fun v z hz => ?_⟩
  have e := h _ hz
  simp only [Coordinates.point,add_sub_cancel_right,c.O.symm.norm_map] at e
  constructor
  · exact le_trans (le_of_sq_le_sq (by rw [stack_norm]; linarith [sq_nonneg z])
      (norm_nonneg _)) e
  · exact le_trans (le_of_sq_le_sq (by rw [stack_norm,sq_abs]; linarith [sq_nonneg ‖v‖])
      (norm_nonneg _)) e

def slice (φ : ℝ × Space → ℝ) (v : Tangent) (t z : ℝ) := φ (t,c.point v z)

def diff (φ : ℝ × Space → ℝ) (v : Tangent) (i : ℝ × Space) (t z : ℝ) :=
  fderiv ℝ φ (t,c.point v z) i

theorem window (k : IsCompact D) (h : Compact T D φ) (v : Tangent) :
    Line.Window T (slice c φ v) := by
  obtain ⟨R,q⟩ := in_bounds c k
  refine ⟨R,fun t ht z hz => ?_⟩
  exact by_contra fun a => h.support t ht _ (fun j => hz.not_ge (q v z j).2)
    (subset_tsupport _ a)

theorem diff_smooth (h : Compact T D φ) (v : Tangent) (i : ℝ × Space) :
    ContDiff ℝ 1 (Function.uncurry (diff c φ v i)) := by
  have a : ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1,c.point v z.2)) := by
    change ContDiff ℝ 1 (fun z : ℝ × ℝ => (z.1,matrix c (v,z.2) + c.origin))
    fun_prop
  exact ((h.smooth.fderiv_right (by simp)).comp a).clm_apply contDiff_const

theorem partials (h : Compact T D φ) (v : Tangent) :
    Line.Partials (slice c φ v) (diff c φ v (1,0)) (diff c φ v (0,normVec c)) := by
  refine ⟨fun t z => ?_,(diff_smooth c h v _).continuous,(diff_smooth c h v _).continuous⟩
  have d := (h.smooth.differentiable (by simp) (t,c.point v z)).hasFDerivAt
  have p : HasDerivAt (c.point v) (normVec c) z := by
    have a := ((hasDerivAt_id' z).smul_const (normVec c)).const_add (c.point v 0)
    rw [funext (point_line c v)]
    simpa only [one_smul] using a
  exact ⟨d.comp_hasDerivAt t ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)),
    d.comp_hasDerivAt z ((hasDerivAt_const _ _).prodMk p)⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Plane
