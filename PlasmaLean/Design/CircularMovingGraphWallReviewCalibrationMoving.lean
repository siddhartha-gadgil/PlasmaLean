/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationError

/-! # A single continuous graph describes the image of both the sheet and the open interior -/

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

namespace Geometry
open Audit.Custom

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {W P : Set Space}
    {b : Audit.Custom.Normal Ψ i} {g f : Label} {r s d : ℝ} {p q : Plane} {x : Space}

namespace Travel
variable {V : Space → Space} {Φ : Space ≃ₜ Space} {A : Space → ℝ} {K L t : ℝ}

structure Moved (P : Set Space) (b : Audit.Custom.Normal Ψ i)
    (V : Space → Space) (Φ : Space ≃ₜ Space) (s C : ℝ) (g : Label) : Prop where
  small : Small b g
  surface : Φ '' range (movedPoint Ψ i) = graph Ψ i g
  interior : Φ '' P = body P b g
  error : ∀ p, |g p - s*⟪V (movedPoint Ψ i p),outward Ψ i p⟫| ≤ C*s^2

theorem Moved.weaken {C C' : ℝ} (h : Moved P b V Φ s C g) (k : C ≤ C') :
    Moved P b V Φ s C' g :=
  ⟨h.small,h.surface,h.interior,fun p => (h.error p).trans
    (mul_le_mul_of_nonneg_right k (sq_nonneg _))⟩

theorem small_step (K : ℝ) : ∀ᶠ s : ℝ in 𝓝 0, |s| * K ≤ 1/8 := by
  have c : Continuous (fun s : ℝ => |s| * K) := continuous_id'.abs.mul continuous_const
  exact (c.continuousAt.eventually (gt_mem_nhds
    (show |(0:ℝ)| * K < 1/8 by norm_num))).mono fun _ e => e.le

theorem move {R z : ℝ → ℝ → ℝ} (b : Audit.Custom.Normal Ψ i)
    (a : Solid Ψ i (core R z)) (emb : EmbeddedTorus R z) (point : movedPoint Ψ i = Forms.torusMap R z)
    (v : Speed V K) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in 𝓝 0, ∀ {Φ : Space ≃ₜ Space}, MapAt V s Φ →
      ∃ g, Moved (core R z) b V Φ s C g := by
  obtain ⟨A,L,d,w⟩ := gauge b a.reg
  obtain ⟨e,p,near⟩ := away_core (U := narrow b d) emb (by
    rw [← point]
    rintro _ ⟨p,rfl⟩
    exact near_sheet b p w.small)
  have pl := w.pos
  have pk := v.pos
  have f : Continuous (fun s : ℝ => |s| * K) := continuous_id'.abs.mul continuous_const
  have k := (continuous_const.mul f).continuousAt.eventually (gt_mem_nhds
    (show L*(|(0:ℝ)| * K) < d by simpa using w.small))
  have r := f.continuousAt.eventually (gt_mem_nhds
    (show |(0:ℝ)| * K < e by simpa using p))
  refine ⟨price L K,by unfold price; positivity,?_⟩
  filter_upwards [k,r,small_step K] with s m n t Φ j
  obtain ⟨g,h⟩ := w.zeros v j m t
  obtain ⟨u,x⟩ := image_solid a v w j m t h
    (near Φ (fun x => (j.travel v x).trans_lt n))
  exact ⟨g,h.small,x,u,height v w j h⟩

end Travel

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
