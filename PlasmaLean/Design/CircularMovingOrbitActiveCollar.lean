/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitMultiply
public import PlasmaLean.Design.CircularMovingOrbitAlgebra

/-! # Collar estimates for translated active fields -/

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
open Fields.QSRank AmbientShift
open CoilControl.Newtonian Newtonian.Smooth





open scoped fwdDiff


variable {U O S : Set Space} {M : ℝ → ShapeCoefficient} {a b n : ℕ}




open scoped ContDiff

variable {q : ℕ} {K : Set Space}

private theorem matrix_delta (M : ℝ → ShapeCoefficient) (x : Space) (t h : ℝ) (k : ℕ) :
    (Δ_[h] ^[k] M t) x = Δ_[h] ^[k] (fun z => M z x) t := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',fwdDiff,sub_apply,ih]

private theorem outside_delta (off : ∀ t x, x ∉ K → M t x = M 0 x)
    {x : Space} (hx : x ∉ K) (t h : ℝ) (k : ℕ) (p : 0 < k) :
    (Δ_[h] ^[k] M t) x = 0 := by
  rw [matrix_delta]
  have e : (fun z => M z x) = fun _ => M 0 x := funext fun t => off _ _ hx
  rw [e]
  cases k with
  | zero => omega
  | succ k =>
    clear p
    induction k generalizing t with
    | zero => simp [fwdDiff]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [fwdDiff,ih,sub_zero]

theorem CollarData.of_limited {V : Set Space} (hK : IsCompact K)
    (smooth : ContDiff ℝ 14 M) (off : ∀ t x, x ∉ K → M t x = M 0 x)
    (cover : (U ∩ K) \ S ⊆ V)
    (away : RegularPart V (fun x t => M t x))
    (c : LimitedProfile K (fun x t => M t x)) :
    CollarData 14 18 U S M := by
  have data (k : ℕ) (hk : k ≤ 18+1) :
      DyCost 18 k K (fun j x => (Δ_[dyStep j] ^[k] M 0) x) := by
    simpa only [matrix_delta,zero_smul] using c.cost k 0 (by omega)
  have fin (k j : ℕ) (pk : 0 < k) :
      Integrable (fun x => ‖(Δ_[dyStep j] ^[k] M 0) x‖^2) volume := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Δ_[dyStep j] ^[k] M 0).continuous.norm.pow _
    · apply HasCompactSupport.of_support_subset_isCompact hK
      intro x hx
      by_contra h
      exact hx (by simp [outside_delta off h _ _ k pk])
  have b (k j : ℕ) (pk : 0 < k) : matrixMass U (Δ_[dyStep j] ^[k] M 0) ≤
      ∫ x in K, ‖(Δ_[dyStep j] ^[k] M 0) x‖^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [outside_delta off hx _ _ k pk])]
    exact setIntegral_le_integral (fin k j pk) (.of_forall fun _ => sq_nonneg _)
  refine ⟨fun a _ ha => ?_,fun a ha le => ?_,fun a ha le => ?_,?_⟩
  · apply AtOrder.regular
    have s : ContDiffAt ℝ a M 0 := (smooth.of_le (by exact_mod_cast ha)).contDiffAt
    exact contDiffAt_const.clm_comp (((multiplier U).contDiff.contDiffAt.comp 0 s).clm_comp
      contDiffAt_const)
  · refine ⟨.of_forall (fun j => (fin a j (by omega)).integrableOn),fun O op sub => ?_⟩
    obtain ⟨C,p,e⟩ := away a 0 (by omega)
    refine ⟨C,p,.of_forall (fun j x hx => ?_)⟩
    by_cases h : x ∈ K
    · rw [matrix_delta]
      simpa only [zero_smul] using e j x (cover ⟨⟨hx.1,h⟩,fun m => hx.2 (sub m)⟩)
    rw [outside_delta off h _ _ _ (by omega),norm_zero]
    have pp := dyStep_pos j
    positivity
  · obtain ⟨B,p,h⟩ := (data a (by omega)).low le
    exact ⟨B,p,.of_forall (fun j => (b a j (by omega)).trans (h j))⟩
  · apply ((data (18+1) le_rfl).top rfl).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    intro j
    exact mul_le_mul_of_nonneg_left (b _ j (by omega)) (by positivity)


end Persist.GraphMetric

namespace Persist.AmbientShift

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary GraphMetric
open scoped ShapeCoefficient ContDiff

variable {P Q : AmbientShift} {U V L K S : Set Space} {A : ShapeCoefficient}
    {v : gradientSpace U}

private theorem backward_adj (P : AmbientShift) :
    ContDiff ℝ 19 (Function.uncurry
      (fun x t => (P.backward t x).adjoint)) := by
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact adj.contDiff.comp ((P.backward_smooth.of_le (by simp)).comp
    (contDiff_snd.prodMk contDiff_fst))

private theorem piola_nineteen (P : AmbientShift) :
    ContDiff ℝ 19 (Function.uncurry (fun x t => P.piolaMatrix t x)) :=
  (P.piolaMatrix_smooth.of_le (by simp)).comp (contDiff_snd.prodMk contDiff_fst)

/-- A shifted coefficient has the required endpoint and off-collar estimates,
including the two matrix factors contributed by changing variables. -/
theorem active_collar (hL : IsCompact L) (hv : IsCompact V)
    (cover : (U ∩ L) \ S ⊆ V) (fp : ∀ t x, x ∉ L → P.move t x = x)
    (p : ActiveField L V P A) :
    ∃ M : ℝ → ShapeCoefficient, (∀ t x, M t x = P.shiftMatrix A t x) ∧
      GraphMetric.CollarData 14 18 U S M := by
  have c : MatrixData 14 A := ⟨p.base.smooth, L,hL,p.base.fixed⟩
  obtain ⟨M,_,_,cm,e,_⟩ := c.translate P
  refine ⟨M,e,GraphMetric.CollarData.of_limited hL (by simpa using cm) ?_ cover ?_ ?_⟩
  · intro t x hx
    have j : ∀ s, P.jac s x = ContinuousLinearMap.id ℝ Space := by
      intro s
      have h : P.move s =ᶠ[𝓝 x] id := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact fp s y hy
      rw [AmbientShift.jac,h.fderiv_eq,fderiv_id]
    simp only [e,shiftMatrix,piolaMatrix,backward,fp _ _ hx,j]
  · simp_rw [e]
    have a : RegularPart V (fun x t => A (P.move t x)) := p.away
    let T := ContinuousLinearMap.compL ℝ Space Space Space
    exact (RegularPart.smooth hv (piola_nineteen P)).bilinear T
      (a.bilinear T (RegularPart.smooth hv (backward_adj P)))
  · simp_rw [e]
    let T := ContinuousLinearMap.compL ℝ Space Space Space
    exact (LimitedProfile.smooth hL (piola_nineteen P)).bilinear hL T
      (p.limit.bilinear hL T (LimitedProfile.smooth hL (backward_adj P)))

/-- Multiplication by an active matrix followed by gradient projection preserves
the full regularity space for the two angular shifts. -/
theorem RegularOrbit.active_mul (mu : MeasurableSet U) (inv : ∀ t, P.move t '' U = U)
    (cp : IsCompact K) (inq : ∀ t, Q.move t '' U = U)
    (nz : ∀ x ∈ K, P.angularNormal Q x ≠ 0)
    (cs : IsCompact S) (sub : S ⊆ interior K) (side : ∀ x ∈ S, Cone.Side U x)
    (a : RegularOrbit P Q K v) (hL : IsCompact L) (hv : IsCompact V)
    (cover : (U ∩ L) \ S ⊆ V) (fp : ∀ t x, x ∉ L → P.move t x = x)
    (fq : ∀ t x, x ∉ L → Q.move t x = x)
    (p : ActiveField L V P A) (q : ActiveField L V Q A) :
    RegularOrbit P Q K (matrix U A v) := by
  obtain ⟨_,e,m⟩ := active_collar hL hv cover fp p
  obtain ⟨_,d,r⟩ := active_collar hL hv cover fq q
  have c : MatrixData 14 A := ⟨p.base.smooth,L,hL,p.base.fixed⟩
  exact a.matrix_mul mu inv cp inq nz cs sub side (c.lower (by norm_num)) e d m r

end Persist.AmbientShift
end PlasmaLean.Circular.Construction.Flow
