/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastHigh
public import PlasmaLean.Design.CircularMovingGraphRelResolvedUniformScan

/-! # Small retarded scans for rapid charged scattering on one fixed pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
open SheetRun
open Pulse.Discrepancy.Exterior Pulse.Exterior Column
open Pulse.Discrepancy Pulse.Transport Pulse.Discrepancy.Comparison
open Average (Spacetime)

variable {τ β e T P₀ R N Q L S A : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors}
    {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
    {w Λ : ℝ} {pw : 0 < w} {pl : 0 < Λ} {f₀ : Total}
    {α : ℕ → Fin 6 → ℝ}

variable (r : ∀ n, Run v pw pl e T p P P₀ R N Q L s f₀ (k n)
    (cube_meas (α n)) (δ n))

open Pulse.Retarded Pulse.Retarded.Tail

/-- High-momentum contributions on all backward light cones are small up to
every strict prefix reached by the sequence. Only charged angular rates
must diverge. The launch and the length scales are fixed. -/
theorem Run.rapid_scan {W : ℝ} (bound : Run.Bounded r W) (ql : Q < L)
    (pq : 1 ≤ Q) (hq : P₀ ≤ Q)
    (rapid : ∀ i, charges e i ≠ 0 → Tendsto (fun n => α n i) atTop atTop)
    (unit : ∀ n, (k n).UnitAt (ε n)) (lim : Tendsto ε atTop (𝓝 0))
    (small : ∀ n, 0 < δ n) (thin : Tendsto δ atTop (𝓝 0))
    (reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ (r n).time)
    (short : A ∈ Ioo 0 S) (η : ℝ) (pe : 0 < η) :
    ∀ᶠ n in atTop, ∀ y : Space, ∀ᵐ t ∂volume.restrict (Icc 0 A),
      scan (Q+2) (r n).f (doubled (k n) y) t ≤ η := by
  by_contra! bad
  obtain ⟨φ,mono,excess⟩ := extraction_of_frequently_atTop bad
  choose b fail using excess
  have m := mono.tendsto_atTop
  have pl' := (zero_le_one.trans pq).trans ql.le
  have pn := (r 0).source.safe.growth
  have pm := (r 0).source.safe.start
  let d : 0 ≤ P.A+T*N := by positivity
  let s' := Sensors.radial _ d (Rel.Collision.A+7000) le_rfl
  obtain ⟨G,sample⟩ := Pulse.frames (T:=fun n => (r (φ n)).time)
    b s' (fun n => (r (φ n)).pulse.evolution.equation.cont)
    (fun t ht => m.eventually (reach t ht)) (fun n => (r (φ n)).support) (by
      intro n t ht
      exact ((r (φ n)).pulse.evolution.box t ht).mono
        (add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans (r (φ n)).le) pn) _))
  have tails := Run.rapid_tail r bound pq hq rapid small thin
  have high := Run.rapid_high (α:=α ∘ φ) (k:=k ∘ φ) (δ:=δ ∘ φ)
    (fun n => r (φ n)) (m.eventually bound) (fun _ => small _) pq pl' sample
    ⟨short.1.le,short.2⟩ (fun a ha => m.eventually (tails a ha))
  have ok := Tail.frames_scan (k:=k ∘ φ) (δ:=ε ∘ φ) sample short.2 strictMono_id
    high (fun _ => unit _) (lim.comp m) η pe
  obtain ⟨n,t⟩ := ok.exists
  obtain ⟨_,a,j⟩ := ((fail n).and_eventually t).exists
  exact a.not_ge (j _ (by simp))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
