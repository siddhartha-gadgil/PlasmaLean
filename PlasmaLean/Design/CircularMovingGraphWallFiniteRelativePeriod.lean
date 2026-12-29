/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteRelativePrimitive

/-! # Homotopy formula on a domain with prescribed wall flux -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Relative

open WallVacuum

variable {D W O : Set Space} {B V X Y Z L : Space → Space} {Φ χ : Space ≃ₜ Space}
    {U : Space → Space} {E : Plane → Space} {r t : ℝ} {x : Space}

open MaterialPath

variable {P : ℝ × Space → Space}

theorem invariant (s : Side D B)
    (c : ContDiff ℝ 2 P) (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X)
    (same : EqOn X B D)
    (z : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ D, fieldCurl L (P (t,x)) = 0)
    (no : ∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ 1 (fun x => MaterialPath.potential P L (t,x)) →
      (∫ x in D, fderiv ℝ (fun y => MaterialPath.potential P L (t,y)) x (B x)) = 0) :
    (∫ x in D, work P L X (1,x)) = ∫ x in D, work P L X (0,x) := by
  let F := fun t x => work P L X (t,x)
  let G := fun t x => fderiv ℝ (work P L X) (t,x) (1,0)
  obtain ⟨cw,cp⟩ := work_reg c a b
  have g : Continuous (Function.uncurry G) :=
    (cw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure) s.cp.measure_lt_top⟩
  have i : Continuous (F 0) := cw.continuous.comp (continuous_const.prodMk continuous_id)
  have supp : ∀ᵐ x ∂volume.restrict D, x ∈ closure D :=
    (ae_restrict_mem s.md).mono fun _ hx => subset_closure hx
  refine (Persist.weak_transport (F := F) (G := G) s.cp supp g.continuousOn ?_ ?_
    (side_int s i.continuousOn)).2
  · intro x _ t _
    exact ((cw.differentiable one_ne_zero (t,x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))
  intro t ht
  have cf : ContDiff ℝ 1 (fun y => MaterialPath.potential P L (t,y)) :=
    cp.comp (contDiff_const.prodMk contDiff_id)
  refine (setIntegral_congr_fun s.md ?_).trans (no t ht cf)
  intro x hx
  exact (spatial_rate c a b t x (z t ht x hx)).trans (by rw [same hx])


variable {R S : ℝ → ℝ → ℝ}

theorem period (w : Small W Φ) (z : Small W χ) (e : EqOn Φ χ (range (torusMap R S)))
    (s : Side (W \ core R S) B)
    (emb : EmbeddedTorus R S) (op : IsOpen (core R S)) (cp : IsCompact (closure (core R S)))
    (cw : IsCompact (closure W)) (sub : core R S ⊆ W)
    (a : ContDiff ℝ 1 L) (b : ContDiff ℝ 1 X) (same : EqOn X B (W \ core R S))
    (closed : ∀ y ∈ Φ '' (W \ core R S), fieldCurl L y = 0) :
    Endpoint.period (W \ core R S) L X Φ = Endpoint.period (W \ core R S) L X χ := by
  have c : ContDiff ℝ 2 (blend Φ χ) := by
    obtain ⟨_,g,_⟩ := w
    obtain ⟨_,h,_⟩ := z
    exact smooth g h
  have k := invariant s c a b same (fun _ ht _ hx => closed _ (gap w z e hx ht))
    (fun r _ cr => gradient s emb op cp cw sub cr (support w z r L)
      fun q => primitive c (e (mem_range_self q)) r L)
  rw [← Endpoint.slice c,← Endpoint.slice c] at k
  simpa only [start,finish] using k.symm

end Relative
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
