/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeFixedPeriods

/-! # Pullback by a map that fixes the outer sheet pointwise -/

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

theorem fixed_support {L : Set Space} (cl : IsClosed L) (e : EqOn Φ id Lᶜ)
    (Y : Space → Space) :
    tsupport (discrepancy Φ (Homeomorph.refl Space) Y) ⊆ L := by
  apply closure_minimal _ cl
  intro x h
  by_contra out
  have ev : ⇑Φ =ᶠ[𝓝 x] ⇑(Homeomorph.refl Space) := by
    filter_upwards [cl.isOpen_compl.mem_nhds out] with y hy
    exact e hy
  apply h
  rw [discrepancy,Pi.sub_apply,covector,covector,ev.fderiv_eq,ev.self_of_nhds,sub_self]

theorem fixed_vessel {L : Set Space} (sub : L ⊆ W) (e : EqOn Φ id Lᶜ) :
    Φ '' W = W := by
  have fix (x) (hx : x ∉ W) : Φ x = x := e (show x ∈ Lᶜ from mt (@sub x) hx)
  ext x
  constructor
  · rintro ⟨y,h,rfl⟩
    by_contra no
    have eq : Φ y = y := Φ.injective (fix _ no)
    exact no (eq.symm ▸ h)
  intro h
  refine ⟨Φ.symm x,?_,Φ.apply_symm_apply _⟩
  by_contra no
  have a := fix _ no
  rw [Φ.apply_symm_apply] at a
  exact no (a ▸ h)

theorem fixed_core {R z : ℝ → ℝ → ℝ} (h : EmbeddedTorus R z)
    (cp : IsCompact (closure (core R z))) (ne : (core R z).Nonempty)
    (e : EqOn Φ id (range (torusMap R z))) :
    Φ '' core R z = core R z := by
  simpa using image_core (χ := Homeomorph.refl _) h cp ne e

/-- Fixing just the outer sheet suffices for all the exterior periods.
The open exterior region excludes the closed plasma, and tests are
closed on an open neighbourhood of its closure. -/
theorem fixed_exterior (u : WallData v H μ p q b i o U J D W Ψ C)
    (glob : GlobalMagnetic (v.field H))
    (c : ContDiff ℝ 2 Φ) {L : Set Space} (cp : IsCompact L) (sub : L ⊆ W)
    (e : EqOn Φ id Lᶜ) (eo : EqOn Φ id (range (torusMap v.S v.w))) :
    FixedExterior (W \ closure (core v.S v.w)) (H+v.correction.Y) Φ := by
  have inside : core v.R v.z ⊆ core v.S v.w := subset_closure.trans v.nested
  have ne : (core v.R v.z).Nonempty := ⟨_,u.pressure.2.1⟩
  have oc := fixed_core v.dom.outer v.dom.co (ne.mono inside) eo
  have im : Φ '' (W \ closure (core v.S v.w)) = W \ closure (core v.S v.w) := by
    rw [image_sdiff Φ.injective,fixed_vessel sub e,Φ.image_closure,oc]
  have r : ContDiff ℝ 2 (Homeomorph.refl Space) := contDiff_id
  apply FixedPeriods.exterior _ c
  apply fixed_periods c (u.wall.op.measurableSet.diff isClosed_closure.measurableSet)
    (u.wall.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) glob _ im
  · intro Y d
    have reg := (pull_smooth c d).sub (pull_smooth r d)
    have a := null_core u.reg u.ref.oo (u.ref.nest (subset_closure u.axis)) u.ref.dom.co
      u.last u.outer c r eo reg
    exact (BoundaryNull.wall reg ((fixed_support cp.isClosed e Y).trans sub)).diff
      (a.on_closure v.dom.outer) reg u.wall.cp isClosed_closure.measurableSet u.gap
  · intro x hx
    have out : x ∉ core v.S v.w := fun h => hx.2 (subset_closure h)
    have no : x ∉ core v.R v.z := fun h => out (inside h)
    simp [TraceVacuum.field,out,no]

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
