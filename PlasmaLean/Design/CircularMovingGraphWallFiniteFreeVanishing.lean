/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeExtension

/-! # Vanishing of relative periods in a prescribed physical cell -/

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

theorem BoundaryNull.annihilate (a : BoundaryNull D P) (c : ContDiff ℝ 1 P)
    (m : MeasurableSet D) (cp : IsCompact (closure D)) (z : ∀ x ∈ D, fieldCurl P x = 0)
    (globalB : GlobalMagnetic B) (eq : EqOn B X D) : (∫ x in D, ⟪X x,P x⟫) = 0 := by
  have p : HasCompactSupport (D.indicator P) := by
    apply HasCompactSupport.of_support_subset_isCompact cp
    intro x hx
    exact subset_closure (by_contra fun n => hx (indicator_of_notMem n P))
  have t : MemLp P 2 (volume.restrict D) :=
    (shell_mem cp c.continuous.continuousOn).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have b := (a.closed c m z).orthogonal (memLp_indicator_iff_restrict m.nullMeasurableSet |>.mpr t) p globalB.2 globalB.1
  rw [← b,← integral_indicator m]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx,indicator_of_mem hx,eq hx,real_inner_comm]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_left]

theorem discrepancy_support (w : Motion i o Ψ W f g V Φ)
    (z : Motion i o Ψ W f g X χ) (Y : Space → Space) :
    tsupport (discrepancy Φ χ Y) ⊆ W := by
  have s : tsupport (discrepancy Φ χ Y) ⊆ tsupport V ∪ tsupport X := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro x h
    by_contra no
    rw [Set.mem_union,not_or] at no
    have e : ⇑Φ =ᶠ[𝓝 x] ⇑χ := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp no.1,
        notMem_tsupport_iff_eventuallyEq.mp no.2] with y a b
      rw [w.map.chart,z.map.chart,a,b]
    apply h
    rw [discrepancy,Pi.sub_apply,covector,covector,e.fderiv_eq,e.self_of_nhds,sub_self]
  exact s.trans (union_subset w.wall.supp z.wall.supp)

theorem pull_smooth (w : ContDiff ℝ 2 Φ) (a : ContDiff ℝ 1 Y) :
    ContDiff ℝ 1 (covector Φ Y) := by
  exact covector_smooth (n := 1) (w.of_le (by norm_num)) a

theorem discrepancy_curl (w : ContDiff ℝ 2 Φ) (z : ContDiff ℝ 2 χ) (a : ContDiff ℝ 1 Y)
    (e : Φ '' D = χ '' D) (t : PlasmaTest (Φ '' D) Y) :
    ∀ x ∈ D, fieldCurl (discrepancy Φ χ Y) x = 0 := by
  have k := t.pull w
  rw [e] at t
  have j := t.pull z
  intro x hx
  rw [discrepancy,fieldCurl,fderiv_sub ((pull_smooth w a).differentiable one_ne_zero x)
    ((pull_smooth z a).differentiable one_ne_zero x),curlOp_sub,← fieldCurl,← fieldCurl]
  exact sub_eq_zero.mpr ((k.2 x hx).trans (j.2 x hx).symm)

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
