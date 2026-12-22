/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackReciprocalCross

/-! # Neumann reciprocity for decaying exterior harmonic potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow



namespace SmoothBoundary

open Construction.Flow.Persist Axis Construction.Flow.PhaseData Fields.QSRank Vacuum
open scoped RealInnerProductSpace Classical

theorem cell_eq {v : AnglePoint → ℝ} (c : Continuous v) :
    cell v = ∫ q, v q ∂cellMeasure := by
  simp only [cell,intervalIntegral.integral_of_le two_pi_pos.le]
  exact (integral_prod _ (cell_integrable c)).symm

theorem reciprocal_on (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a b : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 (volume.restrict (core i.R i.z)ᶜ))
    (mb : MemLp b.Y 2 (volume.restrict (core i.R i.z)ᶜ)) :
    cell ((a.u ∘ i.toTestFace.map) * flux i b.Y) =
    cell ((b.u ∘ i.toTestFace.map) * flux i a.Y) := by
  have cs : ContDiff ℝ 1 (a.scale b) := (a.cu.pow 2).add (b.cu.pow 2)
  have dec : Tendsto (a.scale b) (cocompact Space) (𝓝 0) := by
    unfold HarmonicSide.scale
    simpa using (a.decay.pow 2).add (b.decay.pow 2)
  have im : IntegrableOn (fun x => 2*(‖a.Y x‖^2 + ‖b.Y x‖^2)) (core i.R i.z)ᶜ := by
    have h := ((ma.norm.integrable_mul ma.norm).add (mb.norm.integrable_mul mb.norm)).const_mul
      (2:ℝ)
    simpa [IntegrableOn,pow_two,Pi.mul_def] using h
  have e := decay_flux i out axis cp (a.pair_reg b) (a.pair_div b) cs dec
    (a.scale_pos b) (fun x => by positivity) im (a.scale_estimate b)
  have c (u v : HarmonicSide (core i.R i.z)ᶜ) :
      Continuous ((u.u ∘ i.toTestFace.map) * flux i v.Y) :=
    (u.cu.continuous.comp i.ak.continuous).mul (flux_cont i v.cy.continuous)
  rw [cell_eq (c a b),cell_eq (c b a),← sub_eq_zero,
    ← integral_sub (cell_integrable (c a b)) (cell_integrable (c b a)),← e]
  apply integral_congr_ae
  filter_upwards with q
  simp only [flux,Pi.mul_apply,Function.comp_apply,HarmonicSide.pairFlux,
    inner_sub_left,real_inner_smul_left]
  ring

theorem reciprocal (i : CurvedFace)
    (out : i.Outward (core i.R i.z)) (axis : circle 0 ∈ core i.R i.z)
    (cp : IsCompact (closure (core i.R i.z)))
    (a b : HarmonicSide (core i.R i.z)ᶜ)
    (ma : MemLp a.Y 2 volume) (mb : MemLp b.Y 2 volume) :
    cell ((a.u ∘ i.toTestFace.map) * flux i b.Y) =
    cell ((b.u ∘ i.toTestFace.map) * flux i a.Y) :=
  reciprocal_on i out axis cp a b (ma.restrict _) (mb.restrict _)

end SmoothBoundary

end PlasmaLean.Circular.CoilControl
