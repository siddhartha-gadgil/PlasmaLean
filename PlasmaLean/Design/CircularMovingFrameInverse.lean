/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOperatorDecay

/-! # Smooth inverse of the area-weighted tangential frame -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
open Real CoilControl
open scoped ContDiff

/-- Cramer's rule gives periodic coefficients for either coordinate derivative
in terms of the two surface flux directions. -/
theorem frame_inverse (i : CurvedFace) (d : AnglePoint) :
    ∃ r s : AnglePoint → ℝ, ContDiff ℝ ∞ r ∧ SmoothBoundary.Periodic r ∧
      ContDiff ℝ ∞ s ∧ SmoothBoundary.Periodic s ∧
      ∀ q, i.area q • (r q • i.U q + s q • i.V q) = d := by
  let D := fun q => i.area q * InvariantGraph.area (i.U q) (i.V q)
  have ne (q) : D q ≠ 0 := mul_ne_zero (jac_positive i.toClockFace q).ne'
    (i.frame.choose_spec.choose_spec.2.2.2.2.1 q)
  have cu : ContDiff ℝ ∞ i.U := i.frame.choose_spec.choose_spec.1.contDiff
  have cv : ContDiff ℝ ∞ i.V := i.frame.choose_spec.choose_spec.2.1.contDiff
  have cd : ContDiff ℝ ∞ D :=
    i.area_smooth.mul ((cu.fst.mul cv.snd).sub (cu.snd.mul cv.fst))
  have per (F : AnglePoint → AnglePoint → ℝ) :
      SmoothBoundary.Periodic (fun q => F (i.U q) (i.V q) / D q) := by
    have eq (t) (e : ∀ q, i.toTestFace.map (q+t) = i.toTestFace.map q) (q) :
        F (i.U (q+t)) (i.V (q+t)) / D (q+t) = F (i.U q) (i.V q) / D q := by
      have uv : i.U (q+t) = i.U q ∧ i.V (q+t) = i.V q :=
        i.frame.choose_spec.choose_spec.2.2.2.2.2.1 t e
          (fun x => congrArg i.X (e x)) (fun x => congrArg i.Y (e x)) q
      have ja : i.area (q+t) = i.area q := jac_per e q
      simp only [D,uv.1,uv.2,ja]
    constructor
    · intro x y
      simpa using eq (2*π,0) i.emb.periodicTorus.torusMap_add_θ (x,y)
    · intro x y
      simpa using eq (0,2*π) i.emb.periodicTorus.torusMap_add_φ (x,y)
  have ca : ContDiff ℝ ∞ (fun q => InvariantGraph.area d (i.V q)) :=
    (contDiff_const.mul cv.snd).sub (contDiff_const.mul cv.fst)
  have cb : ContDiff ℝ ∞ (fun q => InvariantGraph.area (i.U q) d) :=
    (cu.fst.mul contDiff_const).sub (cu.snd.mul contDiff_const)
  refine ⟨_,_,ca.div cd ne,per (fun _ v => InvariantGraph.area d v),
    cb.div cd ne,per (fun u _ => InvariantGraph.area u d),?_⟩
  intro q
  have e : InvariantGraph.area (i.U q) (i.V q) • d =
      InvariantGraph.area d (i.V q) • i.U q + InvariantGraph.area (i.U q) d • i.V q := by
    ext <;> simp [InvariantGraph.area] <;> ring
  simp only [Pi.div_apply]
  rw [div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add,← e,
    smul_comm (i.area q),smul_smul (i.area q)]
  change (D q)⁻¹ • D q • d = d
  exact inv_smul_smul₀ (ne q) d

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
