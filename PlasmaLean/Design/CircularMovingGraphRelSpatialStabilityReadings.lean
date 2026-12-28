/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityCompared

/-! # Integrating the launch comparison over all of space -/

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

open PhaseData

def rel (δ v w : ℝ) := w ∈ Icc ((1-δ)*v) ((1+δ)*v)

theorem rel_integral {D : Set Space} {x : ℝ} {f : Space → ℝ}
    (md : MeasurableSet D) (fd : volume D ≠ ⊤) (i : Integrable f)
    (h : ∀ᵐ z, z ∈ D → rel tol x (f z)) :
    rel tol (volume.real D*x) (∫ z in D, f z) := by
  have j : IntegrableOn (fun _ => x) D := integrableOn_const fd
  unfold rel
  rw [← smul_eq_mul (volume.real D) x,← setIntegral_const,← integral_const_mul,← integral_const_mul]
  constructor
  · exact integral_mono_ae (j.const_mul _) i.integrableOn
      (((ae_restrict_iff' md).mpr h).mono fun _ hz => hz.1)
  exact integral_mono_ae i.integrableOn (j.const_mul _)
    (((ae_restrict_iff' md).mpr h).mono fun _ hz => hz.2)

theorem readings {X Y : ℝ} {f : Space → ℝ} (pl : 0 < Λ) (i : Integrable f)
    (h : ∀ᵐ z, (z ∈ scaledInner v Λ → rel tol X (f z)) ∧
      (z ∉ scaledInner v Λ → z ∈ scaledOuter v Λ → rel tol Y (f z)) ∧
      (z ∉ scaledOuter v Λ → f z = 0)) :
    rel tol (volume.real (core v.R v.z)*X + volume.real (core v.S v.w \ core v.R v.z)*Y)
      ((∫ z, f z)/Λ^3) := by
  have m : Measurable (Dilation.back Λ) := by unfold Dilation.back; fun_prop
  have mi := v.dom.oi.measurableSet.preimage m
  have mo := v.dom.oo.measurableSet.preimage m
  have fi : volume (scaledInner v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.ci).measure_lt_top).ne
  have fo : volume (scaledOuter v Λ) ≠ ⊤ :=
    (measure_lt_top_mono subset_closure (Dilation.scale_compact pl v.dom.co).measure_lt_top).ne
  have a := rel_integral mi fi i (h.mono fun _ j => j.1)
  have b := rel_integral (mo.diff mi) (ne_top_of_le_ne_top fo (measure_mono sdiff_subset)) i
    (h.mono fun _ j q => j.2.1 q.2 q.1)
  have u : volume.real (scaledOuter v Λ \ scaledInner v Λ) =
      Λ^3*volume.real (core v.S v.w \ core v.R v.z) :=
    Dilation.volume_scale pl (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet)
  change rel tol (volume.real (scaledOuter v Λ \ scaledInner v Λ) * Y) _ at b
  rw [u] at b
  rw [Dilation.volume_scale pl v.dom.oi.measurableSet] at a
  have d : Disjoint (scaledInner v Λ) (scaledOuter v Λ \ scaledInner v Λ) :=
    disjoint_left.mpr fun _ x y => y.2 x
  have eq := setIntegral_union d (mo.diff mi) i.integrableOn i.integrableOn
  have sub : scaledInner v Λ ⊆ scaledOuter v Λ := preimage_mono v.dom.nested
  rw [union_sdiff_cancel sub,setIntegral_eq_integral_of_ae_compl_eq_zero
    (h.mono fun _ j => j.2.2)] at eq
  rw [eq]
  have p : 0 < Λ^3 := by positivity
  constructor
  · apply (le_div_iff₀ p).mpr
    exact (le_of_eq (by ring)).trans (add_le_add a.1 b.1)
  apply (div_le_iff₀ p).mpr
  exact (add_le_add a.2 b.2).trans_eq (by ring)

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
