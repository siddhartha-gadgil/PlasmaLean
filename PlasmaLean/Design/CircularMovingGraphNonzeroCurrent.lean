/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceBalance
public import PlasmaLean.Design.CircularMovingGraphShellDirection

/-! # Nonzero current from a nonvanishing outer trace -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric


open Frequency



open Stress Fields.CylAlgebra


variable {K O : Set Space} {l μ ρ : ℝ} {I H : Space → Space}

/-- At a maximum of the exterior potential on the face the correction
contributes nothing in a tangent direction. -/
theorem incident_face_nonzero {S w : ℝ → ℝ → ℝ} (emb : EmbeddedTorus S w)
    (a : HarmonicSide (core S w)ᶜ)
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap S w) q v = (I + a.Y) (torusMap S w q))
    (ne : ∀ q, (I + a.Y) (torusMap S w q) ≠ 0) :
    ∃ q, I (torusMap S w q) ≠ 0 := by
  obtain ⟨_,⟨q,rfl⟩,mx⟩ := emb.periodicTorus.isCompact_range_torusMap.exists_isMaxOn
    (range_nonempty _) a.cu.continuous.continuousOn
  have m : IsLocalMax (a.u ∘ torusMap S w) q := Eventually.of_forall fun p => mx (mem_range_self p)
  obtain ⟨v,hv⟩ := tan q
  have hx : torusMap S w q ∈ (core S w)ᶜ := fun h => pathComponentIn_subset h (mem_range_self q)
  have z : fderiv ℝ (a.u ∘ torusMap S w) q v = 0 := by rw [m.fderiv_eq_zero]; rfl
  rw [fderiv_comp q (a.cu.differentiable one_ne_zero _)
    (emb.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) _),
    ContinuousLinearMap.comp_apply,hv,a.grad _ hx] at z
  refine ⟨q,fun h => ?_⟩
  have ny := ne q
  rw [Pi.add_apply,h,zero_add] at ny z
  exact (real_inner_self_pos.mpr ny).ne' z

/-- The scaled reference jet can be separated from zero in every jet norm. -/
theorem reference_jet_ne (o : CurvedFace) (n : ℕ) (pl : 0 < l)
    (inside : closure (core o.R o.z) ⊆ interior K) (oo : o.Outward (core o.R o.z))
    (vac : VacuumField O I) (sub : K ⊆ O)
    (a : HarmonicSide (core o.R o.z)ᶜ)
    (base : EqOn H (I + a.Y) (core o.R o.z)ᶜ)
    (ho : ∀ q, H (o.toTestFace.map q) = o.Y (o.toTestFace.map q)) :
    l • jet K n I ≠ 0 := by
  have eq (q) : (I + a.Y) (o.toTestFace.map q) = o.Y (o.toTestFace.map q) :=
    (base (show o.toTestFace.map q ∈ (core o.R o.z)ᶜ from
      fun h => pathComponentIn_subset h (mem_range_self q))).symm.trans (ho q)
  obtain ⟨q,nq⟩ := incident_face_nonzero (I := I) o.emb a
    (fun q => ⟨o.V q,(o.components.2 q).trans (eq q).symm⟩) (fun q => by
      change (I + a.Y) (o.toTestFace.map q) ≠ 0
      rw [eq,← o.vel]
      intro z
      have h := o.emb.immersion q (z.trans (map_zero _).symm)
      have t : o.speed q * 1 = 0 := congrArg Prod.snd h
      exact (o.pos.trans_le (o.le q)).ne' (by simpa using t))
  have x : o.toTestFace.map q ∈ K := by
    apply interior_subset
    apply inside
    rw [o.closure_core_eq oo]
    exact Or.inr (mem_range_self q)
  intro z
  have e := congrArg (fun j : CoilControl.Jet K n => jetValue j ⟨_,x⟩) z
  change l • jetValue (jet K n I) ⟨_,x⟩ = 0 at e
  rw [jetValue_vacuum vac sub] at e
  exact smul_ne_zero pl.ne' (show I (o.toTestFace.map q) ≠ 0 from nq) e

/-- The measured field cannot be produced by a current supported on a null set. -/
theorem winding_positive_volume {n : ℕ} {J : Space → Space}
    (h : jet K n (volumeField μ J) ≠ 0) :
    0 < volume (Function.support J) := by
  apply pos_iff_ne_zero.mpr
  intro z
  have az : ∀ᵐ y ∂volume, J y = 0 := ae_iff.mpr z
  have ez : volumeField μ J = 0 := by
    funext x
    have eq : (∫ y, currentKernel x y (J y)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [az] with y hy
      simp [hy,currentKernel,cross,crossProduct]
    rw [volumeField,eq,smul_zero]
    rfl
  apply h
  rw [ez]
  funext i
  apply ContinuousMap.ext
  intro x
  rw [jet_apply (f := (0 : Space → Space)) (fun _ _ => contDiffAt_const)]
  simp

/-- A nonzero measured field jet requires at least one coil and nonzero current. -/
theorem winding_nonzero {n N : ℕ} {m : Fin N → Mount} {amps : Fin N → ℝ}
    (h : jet K n (volumeField μ (totalCurrent m ρ amps)) ≠ 0) :
    0 < N ∧ amps ≠ 0 ∧ totalCurrent m ρ amps ≠ 0 := by
  have j : totalCurrent m ρ amps ≠ 0 := by
    intro z
    have pos := winding_positive_volume h
    simp [z] at pos
  have b : amps ≠ 0 := by
    intro e
    apply j
    rw [e]
    funext y
    simp [totalCurrent,Mount.volumeCurrent,Mount.current,Mount.density]
  refine ⟨?_,b,j⟩
  by_contra! e
  have z : N = 0 := by omega
  subst N
  exact b (funext fun i => Fin.elim0 i)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
