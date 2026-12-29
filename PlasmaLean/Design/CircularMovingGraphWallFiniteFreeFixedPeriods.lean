/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeIndependent
public import PlasmaLean.Design.CircularWallPullClosed
public import PlasmaLean.Design.CircularWallShellDiv

/-! # Relative periods on open cells under a fixed-sheet motion -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ Φ χ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
    {P B V X Y Z : Space → Space} {f g : Label}

/-- A diffeomorphism carries the cell onto itself, pulls plasma tests
back to plasma tests, and leaves their pairing with the field unchanged. -/
def FixedPeriods (D : Set Space) (B : Space → Space) (Φ : Space ≃ₜ Space) : Prop :=
  Φ '' D = D ∧ ∀ Y, PlasmaTest D Y → PlasmaTest D (covector Φ Y) ∧
    (∫ x in D, ⟪covector Φ Y x - Y x,B x⟫) = 0

/-- The exterior tests must remain closed on a neighbourhood of
the full closure, which includes the conducting wall. -/
def FixedExterior (D : Set Space) (B : Space → Space) (Φ : Space ≃ₜ Space) : Prop :=
  Φ '' D = D ∧ ∀ Y, ClosedTest (closure D) Y → ClosedTest (closure D) (covector Φ Y) ∧
    (∫ x in D, ⟪covector Φ Y x - Y x,B x⟫) = 0

theorem FixedPeriods.exterior (m : FixedPeriods D B Φ) (c : ContDiff ℝ 2 Φ) :
    FixedExterior D B Φ := by
  refine ⟨m.1,?_⟩
  intro Y t
  have k : ClosedTest (Φ '' closure D) Y := by rw [Φ.image_closure,m.1]; exact t
  refine ⟨k.pull c,(m.2 Y ?_).2⟩
  obtain ⟨Ω,op,s,d,a⟩ := t
  exact ⟨⟨Ω,op,s,d⟩,fun x hx => a x (s (subset_closure hx))⟩

theorem BoundaryNull.on_closure {R z : ℝ → ℝ → ℝ} (h : EmbeddedTorus R z)
    (n : BoundaryNull (core R z) P) : BoundaryNull (closure (core R z)) P := by
  intro ψ d k e
  rw [setIntegral_congr_set (core_closure_ae h)]
  exact n ψ d k e

theorem discrepancy_refl (Φ : Space ≃ₜ Space) (Y : Space → Space) :
    discrepancy Φ (Homeomorph.refl _) Y = covector Φ Y - Y := by
  have e : covector (Homeomorph.refl Space) Y = Y := by
    funext x
    simp [covector]
  rw [discrepancy,e]

theorem fixed_periods (c : ContDiff ℝ 2 Φ) (md : MeasurableSet D)
    (cp : IsCompact (closure D)) (glob : GlobalMagnetic Z) (eq : EqOn Z B D)
    (im : Φ '' D = D)
    (a : ∀ L : Space → Space, ContDiff ℝ 1 L →
      BoundaryNull D (discrepancy Φ (Homeomorph.refl Space) L)) :
    FixedPeriods D B Φ := by
  refine ⟨im,?_⟩
  intro Y t
  have test : PlasmaTest (Φ '' D) Y := by rwa [im]
  refine ⟨test.pull c,?_⟩
  obtain ⟨Ω,op,s,d⟩ := t.1
  obtain ⟨L,l,_,p⟩ := cut_regular cp op s (by norm_num) d
  have tc : PlasmaTest (Φ '' D) L := by
    rw [im]
    refine ⟨⟨univ,isOpen_univ,subset_univ _,l.contDiffOn⟩,?_⟩
    intro x hx
    rw [fieldCurl,(p x (subset_closure hx)).fderiv_eq]
    exact t.2 x hx
  have r : ContDiff ℝ 2 (Homeomorph.refl Space) := contDiff_id
  have e : Φ '' D = Homeomorph.refl Space '' D := by simpa using im
  have k := (a L l).annihilate ((pull_smooth c l).sub (pull_smooth r l)) md cp
    (discrepancy_curl c r l e tc) glob eq
  rw [discrepancy_refl] at k
  refine Eq.trans (setIntegral_congr_fun md ?_) k
  intro x hx
  have hy : Φ x ∈ D := im ▸ mem_image_of_mem Φ hx
  have ex := (p x (subset_closure hx)).self_of_nhds
  have ey := (p _ (subset_closure hy)).self_of_nhds
  simp only [Pi.sub_apply,covector,ex,ey,real_inner_comm (B x)]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
