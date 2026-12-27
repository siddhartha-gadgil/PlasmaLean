/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnPrepareFits
public import PlasmaLean.Design.CircularMovingGraphRelMildWall

/-! # The physical plasma and vacuum seeds at a common phase ceiling -/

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


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)

open Rel.Mild.Column
open Metric

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {μ τ b : ℝ} {a : Preparation} {c : ℝ} {H : Space → Space}
  {v : TraceVacuum l j A B D E} {x : Zone a c 1} {y : Zone a c 0.9}
  {e M P R L : ℝ} {w : Total} {u₀ : MaxwellGroup.State}

/-- The same ceiling and cap used to initialize the actual device suffice
for both sides of either sheet and for any homogeneous column. -/
theorem Initialized.fits (h : Initialized v H x y e 1 M P R L w u₀)
    (pl : 0 < L) (ne : (core v.R v.z).Nonempty) :
    Fits (initialSeed x e 1 zero_le_one) M P ∧
    Fits (initialSeed y e 0.9 (by norm_num)) M P ∧
    Fits (vacuumSeed (charges e)) M P := by
  have shell : (core v.S v.w \ closure (core v.R v.z)).Nonempty := by
    by_contra bad
    have eq : closure (core v.R v.z) = core v.S v.w :=
      Subset.antisymm v.nested (fun z hz => by_contra fun out => bad ⟨z,hz,out⟩)
    have cl : IsClopen (closure (core v.R v.z)) :=
      ⟨isClosed_closure,eq.symm ▸ v.dom.oo⟩
    exact v.dom.ci.ne_univ (cl.eq_univ (ne.mono subset_closure))
  have f : Continuous (Dilation.back L) := by unfold Dilation.back; fun_prop
  have g {U : Set Space} (u : U.Nonempty) : (Dilation.back L ⁻¹' U).Nonempty := by
    obtain ⟨z,hz⟩ := u
    exact ⟨L • z,show L⁻¹ • L • z ∈ U by rwa [inv_smul_smul₀ pl.ne']⟩
  have st := h.1.1
  have k : Fits (initialSeed x e 1 zero_le_one) M P :=
    fits_start st (v.dom.oi.preimage f) (g ne) (h.2.1.mono fun _ r => r.1)
  refine ⟨k,fits_start st ((v.dom.oo.sdiff isClosed_closure).preimage f) (g shell) ?_,
    fits_vacuum _ (((initialSeed x e 1 zero_le_one).nonneg (0,0)).trans (k _).1) _⟩
  filter_upwards [h.2.1] with z r hz
  change Dilation.back L z.1 ∈ core v.S v.w \ closure (core v.R v.z) at hz
  change w z = distribution y 0.9 z.2
  simpa only [one_mul] using r.2.1 ⟨hz.1,mt (@subset_closure _ _ _ _) hz.2⟩

theorem Initialized.wall_fits {i o : CurvedFace} {U V Z W : Set Space} {Ψ : Space ≃ₜ Space}
    {C p q : ℝ} (h : Initialized v H x y e 1 M P R L w u₀)
    (pl : 0 < L) (d : WallData v H μ p q b i o U V Z W Ψ C) :
    Fits (initialSeed x e 1 zero_le_one) M P ∧
    Fits (initialSeed y e 0.9 (by norm_num)) M P ∧
    Fits (vacuumSeed (charges e)) M P :=
  h.fits pl (by rw [← d.inner]; exact ⟨_,_,d.axis,rfl⟩)

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
