/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySewn
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityYoung

/-! # Control of any one-zone integral on a moving family of regions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- The local profiles are used as kinetic references only at points
of the given set. Measurable sets need no boundary regularity beyond
the displayed tube condition. -/
theorem variation {C : ℝ} (bd : LaunchCap.Bounds v H C)
    (ref : ReferenceCell a s P 10 L Y V') (e N : ℝ) {J C₀ : ℝ}
    (pJ : 0 ≤ J) (pC : 0 ≤ C₀) (p : 0 < δ) :
    ∃ σ M₀ : ℝ, 0 < σ ∧ 0 ≤ M₀ ∧ ∀ {Λ tol P₀ R Q : ℝ} {rate : Fin 6 → ℝ → ℝ}
      {pt : (0:ℝ) ≤ 10} (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {f : ℝ → Space → Cell}, Traced r f → 0 ≤ P.A+10*N → Continuous H → Sample.Singular L rate →
      15 ≤ Λ → tol ∈ Icc (0:ℝ) σ → ∀ {S : Set Space}, MeasurableSet S → S ⊆ core v.S v.w →
      Tube S C₀ → (∀ b ∈ Dilation.back Λ ⁻¹' S, b ∉ cthickening 13 (frontier (scaledInner v Λ)) →
        b ∉ cthickening 13 (frontier (scaledOuter v Λ)) → Bounded r Y b 1 (J*tol^2)) →
      ∀ t ∈ Retain.I, (∫ z in Dilation.back Λ ⁻¹' S, ‖f t z - V' t‖) ≤
        δ*volume.real (Dilation.back Λ ⁻¹' S) + M₀*Λ^2 := by
  obtain ⟨B,pb,h⟩ := subregion (x:=x) (y:=y) bd ref e N
  obtain ⟨a,ta⟩ := tube_of_regular (regular_core v.dom.inner v.dom.ci)
  have o := regular_core v.dom.outer v.dom.co
  obtain ⟨k,tk⟩ := tube_of_regular o
  let V := volume.real (ball (0:Space) (1/4))
  let U := Species.μ.real (allSlots L)
  let K := U*6*(J/V)
  let G := U*6*((a*15+k*15+C₀*15)/V)*B
  have g : 0 ≤ G := by
    have h₁ : 0 ≤ U := measureReal_nonneg
    have h₂ : 0 ≤ V := measureReal_nonneg
    have := ta.nonneg
    have := tk.nonneg
    unfold G
    positivity
  obtain ⟨σ,pσ,z⟩ := relative_radius K p
  refine ⟨σ,G/(2*δ),pσ,div_nonneg g (by positivity),?_⟩
  intro Λ tol P₀ R Q rate pt r f tr pm ch sg pl lt S ms sub tube loc t ht
  have l : 0 < Λ := by linarith
  let Z := Dilation.back Λ ⁻¹' S
  have mz : MeasurableSet Z := ms.preimage (by unfold Dilation.back; fun_prop)
  have so : Z ⊆ scaledOuter v Λ := preimage_mono sub
  have fd : volume Z ≠ ⊤ :=
    (measure_lt_top_mono (so.trans subset_closure) (Dilation.scale_compact l v.dom.co).measure_lt_top).ne
  have j := h r l (mul_nonneg pJ (sq_nonneg _)) mz so loc
  have c := seam_cost ta tk tube v.dom.nested sub o.bd pl
  have u := (j.mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right c pb))).resolved ref mz fd pm ch sg tr
  have j' : CellsClose f V' Z t (K*volume.real Z*tol^2 + G*Λ^2) := by
    convert u.cells t ht using 1
    unfold K G U V packing
    ring
  exact j'.young p fd (tr.meas.comp_measurable (measurable_const.prodMk measurable_id)) (z tol lt)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
