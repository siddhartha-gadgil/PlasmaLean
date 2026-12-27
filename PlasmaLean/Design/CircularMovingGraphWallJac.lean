/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallJacFlow

/-! # Signed Jacobian of backward flight from an absorbing wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath

open Set MeasureTheory Fields
open scoped RealInnerProductSpace

private def unitVec (i : Fin 3) : Space := EuclideanSpace.single i 1

private theorem det_triple (A : Space →ₗ[ℝ] Space) :
    LinearMap.det A = inner ℝ (cross (A (unitVec 0)) (A (unitVec 1))) (A (unitVec 2)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,unitVec,cross,crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem det_block (L : PhasePoint →L[ℝ] PhasePoint)
    (h : ∀ v : Space, L (0,v) = (0,v)) :
    L.det = ⟪cross (L (unitVec 0,0)).1 (L (unitVec 1,0)).1, (L (unitVec 2,0)).1⟫ := by
  let b := Module.finBasis ℝ Space
  have a : (LinearMap.fst ℝ Space Space).comp (L.toLinearMap.comp
      (LinearMap.inr ℝ Space Space)) = 0 := by
    apply LinearMap.ext
    intro v
    exact congrArg Prod.fst (h v)
  have d : (LinearMap.snd ℝ Space Space).comp (L.toLinearMap.comp
      (LinearMap.inr ℝ Space Space)) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact congrArg Prod.snd (h v)
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix (b.prod b),LinearMap.toMatrix_prod_eq_fromBlocks,a,d,
    map_zero,LinearMap.toMatrix_id,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,
    LinearMap.det_toMatrix,det_triple]
  rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {B : Space → Space} {ψ : Space → V} {m q : ℝ}

/-- The first three coordinates are two surface parameters followed by elapsed time.
The last three are physical velocity at the wall. -/
def ModalFlow.fromWall (F : ModalFlow B ψ m q) (z : V) (K : ℝ × ℝ → Space)
    (p : PhasePoint) := F.run z (-(p.1 2)) (K (p.1 0,p.1 1),p.2)

theorem ModalFlow.fromWall_diff (F : ModalFlow B ψ m q) (z : V) {K : ℝ × ℝ → Space}
    (dk : Differentiable ℝ K) : Differentiable ℝ (F.fromWall z K) := by
  unfold fromWall
  exact (F.smooth z).comp (f := fun p : PhasePoint =>
    (-(p.1 2),K (p.1 0,p.1 1),p.2)) (by fun_prop)

private theorem line {H : PhasePoint → PhasePoint} (d : Differentiable ℝ H)
    (x w : PhasePoint) :
    HasDerivAt (fun r : ℝ => H (x + r • w)) (fderiv ℝ H x w) 0 := by
  have a : HasDerivAt (fun r : ℝ => x + r • w) w 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x)
  refine HasFDerivAt.comp_hasDerivAt (l := H) (l' := fderiv ℝ H x) 0 ?_ a
  simpa using (d x).hasFDerivAt

private theorem first {g : ℝ → PhasePoint} {w : PhasePoint} {t : ℝ} (a : HasDerivAt g w t) :
    HasDerivAt (fun s => (g s).1) w.1 t :=
  (ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t a

/-- The backward time column yields a minus sign. The resulting scalar triple
product already includes the surface area density of the wall chart. -/
theorem ModalFlow.fromWall_det (F : ModalFlow B ψ m q) (c : ContDiff ℝ 1 B)
    (s : ContDiff ℝ 2 ψ) (z : V) {K : ℝ × ℝ → Space}
    (dk : Differentiable ℝ K) (p : PhasePoint) :
    (fderiv ℝ (F.fromWall z K) p).det =
      -⟪cross (fderiv ℝ K (p.1 0,p.1 1) (1,0))
        (fderiv ℝ K (p.1 0,p.1 1) (0,1)),p.2⟫ := by
  let H := F.run z (p.1 2) ∘ F.fromWall z K
  have run : Differentiable ℝ (F.run z (p.1 2)) :=
    (F.smooth z).comp (differentiable_const (c := p.1 2) |>.prodMk differentiable_id)
  have d := run.comp (F.fromWall_diff z dk)
  have eq : (fderiv ℝ H p).det = (fderiv ℝ (F.fromWall z K) p).det := by
    unfold H
    rw [fderiv_comp p (run _) (F.fromWall_diff z dk _)]
    change LinearMap.det (_ ∘ₗ _) = _
    rw [LinearMap.det_comp]
    change (fderiv ℝ (F.run z (p.1 2)) _).det * _ = _
    rw [F.det_run c s,one_mul]
  have hh (u : PhasePoint) :
      H u = F.run z (p.1 2 + -(u.1 2)) (K (u.1 0,u.1 1),u.2) :=
    (F.run_add c s z _ _ _).symm
  change Differentiable ℝ H at d
  have vel (w : Space) : fderiv ℝ H p (0,w) = (0,w) := by
    have a := line d p (0,w)
    simp [hh,F.start] at a
    have b := (hasDerivAt_const (0:ℝ) (K (p.1 0,p.1 1))).prodMk (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p.2)
    simp only [one_smul] at b
    exact a.unique b
  have col (w : Space) (hw : w 2 = 0) :
      (fderiv ℝ H p (w,0)).1 = fderiv ℝ K (p.1 0,p.1 1) (w 0,w 1) := by
    have a := first (line d p (w,0))
    simp [hh,hw,F.start] at a
    have b : HasDerivAt (fun r : ℝ => (p.1 0 + r * w 0,p.1 1 + r * w 1)) (w 0,w 1) 0 := by
      simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (w 0)).const_add (p.1 0)).prodMk
        (((hasDerivAt_id' (0:ℝ)).mul_const (w 1)).const_add (p.1 1)))
    have r := (dk _).hasFDerivAt.comp_hasDerivAt 0 b
    simp only [zero_mul,add_zero,Function.comp_def] at r
    exact a.unique r
  have time : (fderiv ℝ H p (unitVec 2,0)).1 = -p.2 := by
    have a := first (line d p (unitVec 2,0))
    simp [hh,unitVec] at a
    have b := (first (F.all_times c s z (K (p.1 0,p.1 1),p.2) (-(0:ℝ)))).scomp 0
      (hasDerivAt_id' (0:ℝ)).neg
    simp [F.start,force,Function.comp_def] at b
    exact a.unique b
  rw [← eq,det_block _ vel,col _ (by simp [unitVec]),col _ (by simp [unitVec]),time]
  simp [unitVec]

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
