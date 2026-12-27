/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLiftStokes
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Interpolation from a localized Stokes pairing -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace Fields.QSRank
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {U S K : Set Space}
    {V B A : Space → Space} {g : Label}

theorem RegularMove.stokes_flux (r : RegularMove Ψ) (i : CurvedFace)
    (cv : ContDiff ℝ 1 V) (cb : ContDiff ℝ 1 B)
    (tan : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (proj : ∀ q, ⟪V (movedPoint Ψ i q),movedNormal Ψ i q⟫ = g q)
    (ca : ContDiff ℝ 1 A) :
    movedFlux Ψ i (fun y => cross (cross (V y) (B y)) (A y)) =
      -SmoothBoundary.cell (fun q => g q * (faceJac (movedPoint Ψ i) q *
        ⟪A (movedPoint Ψ i q),B (movedPoint Ψ i q)⟫)) := by
  have ck : Continuous (movedPoint Ψ i) := Ψ.continuous.comp i.ak.continuous
  have cg : Continuous g := (funext proj) ▸
    ((cv.continuous.comp ck).inner (r.normal_smooth i).continuous)
  have j : Continuous (faceJac (movedPoint Ψ i)) := by
    rw [funext (r.face_area i)]
    exact (r.area_smooth i).continuous
  have c := cg.mul (j.mul ((ca.continuous.comp ck).inner (cb.continuous.comp ck)))
  have triple (a b w n : Space) :
      ⟪cross (cross a b) w,n⟫ = ⟪b,n⟫ * ⟪w,a⟫ - ⟪a,n⟫ * ⟪w,b⟫ := by
    simp [cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
    ring
  erw [movedFlux,cell_eq c,← integral_neg]
  apply integral_congr_ae
  filter_upwards with q
  rw [r.flux_eq,triple,tan,proj]
  change _ = -(g q * (faceJac (movedPoint Ψ i) q * ⟪A (movedPoint Ψ i q),B (movedPoint Ψ i q)⟫))
  rw [r.face_area]
  ring

theorem RegularMove.trace_control (reg : RegularMove Ψ) (i : CurvedFace)
    (cp : IsCompact S) (inc : U ⊆ S) (ck : IsClosed K) (off : Disjoint K (range (movedPoint Ψ i)))
    (cb : ContDiff ℝ 1 B) (tan : ∀ q, ⟪B (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0)
    (gauss : ∀ F : Space → Space, ContDiff ℝ 1 F → EqOn F 0 K →
      (∫ x in U, fieldDiv F x) = -movedFlux Ψ i F) :
    TraceControl (movedPoint Ψ i) (movedNormal Ψ i) B U := by
  intro u cu per ε pe
  obtain ⟨A,ca,ka,da,t,small⟩ := reg.small_lift i cu
    (fun p q e => per p q (congrArg Ψ e)) ck off (half_pos pe)
  have bd : 2 * Load.energy U A ≤ ε := by
    have m : Integrable (fun x => ‖A x‖^2) :=
      (memLp_two_iff_integrable_sq_norm ca.continuous.aestronglyMeasurable).mp
        (ca.continuous.memLp_of_hasCompactSupport ka)
    have le : Load.energy U A ≤ ∫ x, ‖A x‖^2 :=
      setIntegral_le_integral m (Eventually.of_forall fun _ => sq_nonneg _)
    linarith
  refine ⟨2*Load.energy U (fun y => cross (B y) (fieldCurl A y)),
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro V h cv proj
  let F := fun y => cross (cross (V y) (B y)) (A y)
  have c : ContDiff ℝ 1 (fun y => cross (V y) (B y)) :=
    (crossBilinear.contDiff.comp cv).clm_apply cb
  have cf : ContDiff ℝ 1 F := (crossBilinear.contDiff.comp c).clm_apply ca
  have z : EqOn F 0 K := by
    intro x hx
    have e : A x = 0 := notMem_tsupport_iff_eventuallyEq.mp
      (disjoint_left.mp da hx) |>.self_of_nhds
    simp [F,e,cross,crossProduct]
  have a := stokes_energy cp inc cv cb ca
  rw [gauss F cf z,reg.stokes_flux i cv cb tan proj ca,neg_neg] at a
  simp_rw [t] at a
  exact a.trans (add_le_add_left (mul_le_mul_of_nonneg_right bd
    (integral_nonneg fun _ => sq_nonneg _)) _)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
