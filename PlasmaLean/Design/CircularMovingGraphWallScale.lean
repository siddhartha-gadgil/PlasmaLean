/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFamily
public import PlasmaLean.Design.CircularMovingGraphExteriorDilation

/-! # Closed-test moment constraints under positive dilation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Dilation


open WallVacuum

variable {L : ℝ} {D : Set Space} {T : Map3} {B Z A : Space → Space} {k : Label}

theorem scale_preimage (pl : 0 < L) (D : Set Space) :
    back L⁻¹ ⁻¹' (back L ⁻¹' D) = D := by
  ext x
  simp [back,inv_smul_smul₀ pl.ne']

theorem scale_field (pl : 0 < L) (Z : Space → Space) :
    (Z ∘ back L) ∘ back L⁻¹ = Z := by
  funext x
  simp [back,inv_smul_smul₀ pl.ne']

theorem scale_compact (pl : 0 < L) (cp : IsCompact (closure D)) :
    IsCompact (closure (back L ⁻¹' D)) := by
  let e := (Homeomorph.smulOfNeZero L pl.ne' : Space ≃ₜ Space)
  have a : back L ⁻¹' D = e '' D := by
    rw [e.image_eq_preimage_symm]
    rfl
  rw [a,← e.image_closure]
  exact cp.image e.continuous

theorem closed_scale (pl : 0 < L) (c : ClosedTest (closure (back L ⁻¹' D)) A) :
    ClosedTest (closure D) (A ∘ fun x => L • x) := by
  obtain ⟨U,op,sub,r,z⟩ := c
  let f := fun x : Space => L • x
  have cf : ContDiff ℝ 1 f := by unfold f; fun_prop
  refine ⟨f ⁻¹' U,op.preimage cf.continuous,?_,r.comp cf.contDiffOn (mapsTo_preimage _ _),?_⟩
  · intro x hx
    apply sub
    apply (show MapsTo f (closure D) (closure (back L ⁻¹' D)) from ?_) hx
    apply MapsTo.closure _ cf.continuous
    intro y hy
    simp [f,back,inv_smul_smul₀ pl.ne',hy]
  intro x hx
  have w := z (f x) hx
  change curlOp (fderiv ℝ (fun y => A (L • y)) x) = 0
  rw [fderiv_comp_smul]
  have eq : ∀ M : Space →L[ℝ] Space, curlOp (L • M) = L • curlOp M := by
    intro M
    ext j
    fin_cases j <;> simp [curlOp,mul_sub]
  rw [eq,show curlOp (fderiv ℝ A (L • x)) = 0 from w,smul_zero]

theorem pair_scale (pl : 0 < L) (T : Map3) (B A : Space → Space) (k : Label) :
    facePair (L • T) (B ∘ back L) (L • k) A =
      L^3 * facePair T B k (A ∘ fun x => L • x) := by
  unfold facePair
  rw [faceJac_dilate,← integral_const_mul]
  congr 1
  funext x
  simp only [Pi.smul_apply,Function.comp_apply,back,inv_smul_smul₀ pl.ne',smul_eq_mul,
    real_inner_smul_left]
  ring


theorem solves_scale (pl : 0 < L) (md : MeasurableSet D)
    (s : Solves D (fun a => -facePair T B k a) Z) :
    Solves (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a)
      (Z ∘ back L) := by
  refine ⟨memLp_back pl md s.1,?_⟩
  intro a h
  dsimp only
  have z := s.2 _ (closed_scale pl h)
  dsimp only at z
  rw [pair_scale pl,← mul_neg,← z,← pull_volume pl md]
  simp [back,smul_inv_smul₀ pl.ne']

theorem solves_unscale (pl : 0 < L) (md : MeasurableSet D)
    (s : Solves (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a) Z) :
    Solves D (fun a => -facePair T B k a) (Z ∘ back L⁻¹) := by
  have h := solves_scale (inv_pos.mpr pl) (md.preimage (by unfold back; fun_prop)) s
  rwa [scale_preimage pl,scale_field pl,inv_smul_smul₀ pl.ne',inv_smul_smul₀ pl.ne'] at h

theorem scale_solution_iff (pl : 0 < L) (md : MeasurableSet D) :
    Solves (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a)
      (Z ∘ back L) ↔ Solves D (fun a => -facePair T B k a) Z := by
  refine ⟨fun a => ?_,solves_scale pl md⟩
  simpa only [scale_field pl] using solves_unscale pl md a

theorem energy_unscale (pl : 0 < L) (md : MeasurableSet D) (Z : Space → Space) :
    L^3 * Load.energy D (Z ∘ back L⁻¹) = Load.energy (back L ⁻¹' D) Z := by
  rw [← mass pl md,show (Z ∘ back L⁻¹) ∘ back L = Z by
    simpa only [inv_inv] using scale_field (inv_pos.mpr pl) Z]

theorem energy_ae (e : A =ᵐ[volume.restrict D] Z) : Load.energy D A = Load.energy D Z := by
  exact integral_congr_ae (e.mono fun x hx => by dsimp only; rw [hx])

/-- The least-energy field in the dilated vessel is uniquely the transported
original minimizer. The argument compares against every dilated competitor. -/
theorem least_scale (pl : 0 < L) (md : MeasurableSet D) (cp : IsCompact (closure D))
    {R : ShellL2 D} (s : Least D (fun a => -facePair T B k a) R) :
    ∃ S : ShellL2 (back L ⁻¹' D),
      Least (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a) S ∧
      S =ᵐ[volume.restrict (back L ⁻¹' D)] (R ∘ back L) ∧
      Load.energy (back L ⁻¹' D) S = L^3 * Load.energy D R ∧
      ∀ Y : ShellL2 (back L ⁻¹' D),
        Least (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a) Y → Y = S := by
  have sol := solves_scale pl md s.1
  let S := sol.1.toLp _
  have e : S =ᵐ[volume.restrict (back L ⁻¹' D)] (R ∘ back L) := sol.1.coeFn_toLp
  have m := (energy_ae e).trans (mass pl md R)
  have ls : Least (back L ⁻¹' D) (fun a => -facePair (L • T) (B ∘ back L) (L • k) a) S := by
    refine ⟨⟨Lp.memLp _,fun a c => Eq.trans (integral_congr_ae ?_) (sol.2 a c)⟩,?_⟩
    · exact e.mono fun x hx => by dsimp only; rw [hx]
    intro Y hy
    rw [m,← energy_unscale pl md Y]
    exact mul_le_mul_of_nonneg_left (s.2 _ (solves_unscale pl md hy)) (by positivity)
  exact ⟨S,ls,e,m,fun _ h => (sol.unique (scale_compact pl cp)).unique h ls⟩

end Dilation
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
