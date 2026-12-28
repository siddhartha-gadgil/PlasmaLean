/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityManaged

/-! # Common radius for deposition, all large cuts and protected small cuts -/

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

variable {η : ℝ}

/-- Arbitrarily small fixed fractions are permitted in the guarded hypothesis. -/
theorem fits_small (inner : (core v.R v.z).Nonempty) (p : 0 < η) :
    ∃ θ ∈ Ioc (0:ℝ) η, Fits v θ := by
  have j : 0 < volume.real (core v.R v.z) :=
    ENNReal.toReal_pos (v.dom.oi.measure_pos volume inner).ne'
      (measure_lt_top_mono subset_closure v.dom.ci.measure_lt_top).ne
  have e : ∀ᶠ z : ℝ in 𝓝 (0:ℝ),
      4*z*volume.real (core v.S v.w) < volume.real (core v.R v.z) :=
    (show Continuous (fun z : ℝ => 4*z*volume.real (core v.S v.w)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa))
  have i : ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨θ,a,b,h,m⟩ := (i.and (((gt_mem_nhds p : ∀ᶠ z in 𝓝 (0:ℝ), z < η).and
    ((gt_mem_nhds zero_lt_one : ∀ᶠ z in 𝓝 (0:ℝ), z < 1).and e)).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨θ,⟨a,b.le⟩,⟨a,h.le⟩,m.le⟩

/-- The same measured perturbation has the two rates, the prefix
reserve and all cut estimates at or above the fixed minimum fraction.
Agreement on the past of the remaining portion gives signed transport
on every positive cut. -/
structure Budgeted (q : Survey v W B d D Λ) (η : ℝ)
    (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
    (ha : a.Sharp) (h : PulseHistory 10) : Prop where
  powers : Powers q x y h
  reserve : ∀ t ∈ Retain.I, 0.00038*Fusion.keV*q.tested.cuts.geometry.count q.ρ*t ≤
    Fusion.alphaEnergy/Fusion.fusionEnergy*h.fusion.total t - (h.volume 1).alphaDep.total t
  cuts : ∀ z ∈ Ioc (0:ℝ) 1, η ≤ z ∨ Guard q η r →
    Inventories q h (x.reference ha) (y.reference ha) z
  transport : Guard q η r → FinitePulseTransport (Retain.spatialTarget q.tested.cuts.geometry) h

theorem Small.budgeted (k : Small q x y u δ) (b : Budget v s a P η δ)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u)
    (j : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (th : Spatial.Thermal σ a.p P u) (ha : a.Sharp)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate)
    (pl : 0 < Λ) (p : 1 ≤ SI.light*Λ) (fit : Fits v η)
    (clear : ∀ z ∈ Dilation.back Λ ⁻¹' B,
      z ∈ scaledInner v Λ ∧
      z ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
      z ∉ cthickening 13 (frontier (scaledOuter v Λ))) :
    Budgeted q η r ha l' := by
  have pow := k.rates cfg h size pm tr j pl b.rate
  have all (z) (hz : z ∈ Ioc (0:ℝ) 1) (e : η ≤ z ∨ Guard q η r) :
      Inventories q l' (x.reference ha) (y.reference ha) z := by
    apply k.inventories j th ha hz
    by_cases l : η ≤ z
    · exact k.large pl b hz l
    have g := e.resolve_left l
    exact small_cut hz (le_of_not_ge l) fit.1
      (fun _ ht => g.exact fit p clear tr wall ch sg pl pm cfg h ht)
  exact ⟨pow,fun _ ht => pow.reserve ha ht,all,
    fun g => inventories_transport j.ledger.toCutBalances (fun z hz => all z hz (.inr g))⟩

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
