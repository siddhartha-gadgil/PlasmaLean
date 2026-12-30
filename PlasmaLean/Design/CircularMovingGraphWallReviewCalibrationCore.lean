/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewFinite
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewVacuumIdentity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewCells
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFieldError

/-! # Closed calibration fields and homotopies supported inside the wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

/-- The smooth extension is fixed on each closed reference cell. It may
lose solenoidality across the interface. The first jet agrees on the cell. -/
structure Extension (D : Set Space) (B A : Space → Space) : Prop where
  smooth : ContDiff ℝ 2 A
  same : EqOn A B (closure D)
  jet : EqOn (fderiv ℝ A) (fderiv ℝ B) (closure D)
  test : ClosedTest (closure D) A

/-- Only gradients supported away from the wall are paired with the
stationary field. This permits nonzero wall flux. -/
def Local (D W : Set Space) (B : Space → Space) : Prop :=
  ∀ φ : Space → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ W →
    (∫ x in D, fderiv ℝ φ x (B x)) = 0

theorem local_of_noThrough {K : Set Space} (n : NoThrough D K B) :
    Local D W B := fun _ c _ => n _ (fun _ _ => c.contDiffAt)

def homotopy (V : Space → Space) (z : ℝ × Space) := z.2 + z.1 • V z.2

theorem homotopy_smooth (c : ContDiff ℝ 2 V) : ContDiff ℝ 2 (homotopy V) :=
  contDiff_snd.add (contDiff_fst.smul (c.comp contDiff_snd))

theorem supported (c : ContDiff ℝ 2 V) (s : tsupport V ⊆ W) (A : Space → Space) (t : ℝ) :
    tsupport (fun x => MaterialPath.potential (homotopy V) A (t,x)) ⊆ W := by
  refine Subset.trans (closure_mono ?_) s
  intro x hx
  have d := ((homotopy_smooth c).differentiable (by norm_num)
    (t,x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have y : fderiv ℝ (homotopy V) (t,x) (1,0) = V x := by
    simpa using (d.unique (((hasDerivAt_id' t).smul_const (V x)).const_add x))
  intro n
  apply hx
  change MaterialPath.potential (homotopy V) A (t,x) = 0
  rw [MaterialPath.potential,y,show V x = 0 from n,inner_zero_right]

/-- A single threshold works for the whole straight homotopy, and makes
the endpoint field a closed test on the moved region. -/
theorem Extension.threshold (a : Extension D B A) (cp : IsCompact (closure D)) :
    ∃ η : ℝ, 0 < η ∧ ∀ {V : Space → Space} {h : ℝ}, Size V h → h ≤ η →
      (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl A (homotopy V (t,x)) = 0) ∧
      ∀ {W : Set Space} {Φ : Space ≃ₜ Space}, Chart W V Φ → ClosedTest (closure (Φ '' D)) A := by
  obtain ⟨Ω,o,sub,c,z⟩ := a.test
  obtain ⟨r,p,d⟩ := cp.exists_cthickening_subset_open o sub
  refine ⟨r,p,?_⟩
  intro V h b l
  have inc (t : ℝ) (m : t ∈ Icc (0:ℝ) 1) (x : Space) (e : x ∈ closure D) :
      homotopy V (t,x) ∈ Ω := by
    apply d (mem_cthickening_of_dist_le _ x _ _ e ?_)
    change dist (x+t • V x) x ≤ r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg m.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) m.2).trans ((b x).1.trans l)
  refine ⟨fun t ht x hx => z _ (inc t ht x (subset_closure hx)),?_⟩
  intro W Φ w
  refine ⟨Ω,o,?_,c,z⟩
  rw [← Φ.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  simpa only [homotopy,one_smul,w.chart] using inc 1 ⟨zero_le_one,le_rfl⟩ x hx

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
