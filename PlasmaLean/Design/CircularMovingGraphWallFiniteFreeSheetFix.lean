/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeFixedExterior

/-! # The sheet-fixing lemma on all three open cells -/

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

/-- The exterior conclusion needs the outer sheet fixed. If the other
sheet is fixed too, all plasma periods are preserved as well. Here Φ
can be any C² homeomorphism supported in a compact subset of the vessel.
The pullback assertions do not need a bound on Φ or its derivative. -/
theorem sheet_fix (u : WallData v H μ p q b i o U J D W Ψ C)
    (glob : GlobalMagnetic (v.field H))
    (c : ContDiff ℝ 2 Φ) {L : Set Space} (cp : IsCompact L) (sub : L ⊆ W)
    (e : EqOn Φ id Lᶜ) (eo : EqOn Φ id (range (torusMap v.S v.w))) :
    FixedExterior (W \ closure (core v.S v.w)) (H+v.correction.Y) Φ ∧
    (EqOn Φ id (range (torusMap v.R v.z)) →
      FixedPeriods (core v.R v.z) v.F Φ ∧
      FixedPeriods (core v.S v.w \ closure (core v.R v.z)) v.G Φ) := by
  refine ⟨fixed_exterior u glob c cp sub e eo,?_⟩
  intro ei
  have inside : core v.R v.z ⊆ core v.S v.w := subset_closure.trans v.nested
  have ne : (core v.R v.z).Nonempty := ⟨_,u.pressure.2.1⟩
  have oc := fixed_core v.dom.outer v.dom.co (ne.mono inside) eo
  have ic := fixed_core v.dom.inner v.dom.ci ne ei
  have im : Φ '' (core v.S v.w \ closure (core v.R v.z)) =
      core v.S v.w \ closure (core v.R v.z) := by
    rw [image_sdiff Φ.injective,oc,Φ.image_closure,ic]
  have r : ContDiff ℝ 2 (Homeomorph.refl Space) := contDiff_id
  have reg (Y) (d : ContDiff ℝ 1 Y) := (pull_smooth c d).sub (pull_smooth r d)
  have a (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oi u.axis u.ref.dom.ci u.first u.inner c r ei (reg Y d)
  have b' (Y) (d : ContDiff ℝ 1 Y) :=
    null_core u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
      u.last u.outer c r eo (reg Y d)
  refine ⟨fixed_periods c v.dom.oi.measurableSet v.dom.ci glob ?_ ic a,
    fixed_periods c (v.dom.oo.measurableSet.diff isClosed_closure.measurableSet)
      (v.dom.co.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) glob ?_ im ?_⟩
  · intro x hx
    simp [TraceVacuum.field,hx]
  · intro x hx
    have no : x ∉ core v.R v.z := fun h => hx.2 (subset_closure h)
    simp [TraceVacuum.field,hx.1,no]
  · intro Y d
    exact (b' Y d).diff ((a Y d).on_closure v.dom.inner) (reg Y d)
      v.dom.co isClosed_closure.measurableSet v.nested

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
