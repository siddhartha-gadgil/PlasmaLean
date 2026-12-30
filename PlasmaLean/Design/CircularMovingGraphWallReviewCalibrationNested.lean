/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationSurface

/-! # Disjoint closed collars preserve nesting for all continuous graphs -/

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

variable {Q : Set Space}

theorem band_connected (b : Audit.Custom.Normal Ψ i) (h : RegularMove Ψ) :
    IsPreconnected b.band := by
  have c : IsPreconnected (cellBand b.width) :=
    isPreconnected_Icc.prod (isPreconnected_Icc.prod isPreconnected_Icc)
  exact c.image _ (tube_smooth h i).continuous.continuousOn

theorem no_straddle (a : Solid Ψ i P) {Z : Set Space}
    (c : IsPreconnected Z) (e : ∀ p, movedPoint Ψ i p ∉ Z) :
    Z ⊆ P ∨ Z ⊆ (closure P)ᶜ := by
  apply c.subset_or_subset a.op isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure)
  intro x hx
  by_cases t : x ∈ P
  · exact Or.inl t
  right
  rw [mem_compl_iff,a.cl]
  intro h
  obtain ⟨p,rfl⟩ := h.resolve_left t
  exact e p hx

theorem nested (a : Solid Ψ i P) (u : Solid Ψ o Q)
    (k : closure P ⊆ Q) (v : closure Q ⊆ W)
    (d : Audit.Custom.Bands Ψ i o W) (f g : Label) :
    body P d.first f ⊆ body Q d.second g ∧ body Q d.second g ⊆ W := by
  have h : d.first.band ⊆ Q :=
    (no_straddle u (band_connected d.first a.reg)
      (fun p t => disjoint_left.mp d.disjoint t (sheet_mem d.second p))).resolve_right
      (fun e => e (sheet_mem d.first 0) (subset_closure (k
        (by rw [a.cl]; exact Or.inr (mem_range_self _)))))
  have l : d.second.band ⊆ (closure P)ᶜ :=
    (no_straddle a (band_connected d.second u.reg)
      (fun p t => disjoint_left.mp d.disjoint (sheet_mem d.first p) t)).resolve_left
      (fun e => u.not_mem 0 (k (subset_closure (e (sheet_mem d.second 0)))))
  constructor
  · intro x hx
    by_cases e : x ∈ d.first.band
    · exact (off_body (fun t => disjoint_left.mp d.disjoint e t)).mpr (h e)
    have s := subset_closure ((off_body e).mp hx)
    exact (off_body (fun t => l t s)).mpr (k s)
  intro x hx
  by_cases e : x ∈ d.second.band
  · exact d.inside (Or.inr e)
  exact v (subset_closure ((off_body e).mp hx))

def volumeTerms (P Q W : Set Space) (F G H : Space → ℝ) :=
  (∫ x in P, F x) + (∫ x in Q \ closure P, G x) + (∫ x in W \ closure Q, H x)

theorem volumeTerms_eq (p : IsOpen P) (q : IsOpen Q)
    (k : P ⊆ Q) (v : Q ⊆ W)
    (mp : closure P =ᵐ[volume] P) (mq : closure Q =ᵐ[volume] Q)
    (w : IsCompact (closure W))
    {F G H : Space → ℝ} (c : Continuous F) (s : Continuous G) (e : Continuous H) :
    volumeTerms P Q W F G H = (∫ x in W, H x) -
      (∫ x in P, (G-F) x) - (∫ x in Q, (H-G) x) := by
  have pg := (compact_int w s).mono_set (k.trans v)
  have ph := (compact_int w c).mono_set (k.trans v)
  have qg := (compact_int w s).mono_set v
  have qh := (compact_int w e).mono_set v
  have pm : Q \ closure P =ᵐ[volume] Q \ P := by
    filter_upwards [mp] with x hx
    simp only [Set.mem_sdiff,hx]
  have qm : W \ closure Q =ᵐ[volume] W \ Q := by
    filter_upwards [mq] with x hx
    simp only [Set.mem_sdiff,hx]
  rw [volumeTerms,setIntegral_congr_set pm,setIntegral_congr_set qm,
    setIntegral_sdiff p.measurableSet qg k,setIntegral_sdiff q.measurableSet (compact_int w e) v]
  simp only [Pi.sub_apply]
  rw [integral_sub pg ph,integral_sub qh qg]
  ring

end Geometry

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
