/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityActivation

/-! # SI power comparison through the full occupied region and collar -/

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

variable {C G α β' : ℝ} {f : Cell → ℝ}

/-- A local meter gives a uniform spatial estimate at every time.
The coefficient incorporates a cap at points outside the launch. -/
theorem meter_gap (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (size : P.A+10*N ≤ s.v.M) (pm : 0 ≤ P.A+10*N)
    (tr : Traced r u) (ht : t ∈ Retain.I)
    (lo : f ((inventory x).cell t) = 10^20*α)
    (hi : f ((inventory y).cell t) = 9*10^19*β')
    (bd : ∀ w, Planar.Kinetic.Packed P (P.A+10*N) L w → |f w| ≤ C)
    (lip : ∀ {w z}, Operation.Covered P s L w → Operation.Covered P s L z →
      |f w - f z| ≤ C*‖w-z‖)
    (z : Space) :
    |f (Operation.restore u t z) - (scaledOuter v (SI.light*Λ)).indicator
      (nominal (scaledInner v (SI.light*Λ)) α β') z| ≤ C * gap v Λ x y u t z := by
  classical
  obtain ⟨i,o,e⟩ := gap_values (x:=x) (y:=y) (u:=u) (v:=v) (t:=t) (Λ:=Λ) z
  have a : Operation.Covered P s L (Operation.restore u t z) :=
    actual cfg size tr t _
  by_cases m : z ∈ scaledOuter v (SI.light*Λ)
  · rw [indicator_of_mem m,nominal]
    by_cases j : z ∈ scaledInner v (SI.light*Λ)
    · rw [piecewise_eq_of_mem _ _ _ j,← lo,i j]
      exact lip a (reference cfg h.inner ht)
    rw [piecewise_eq_of_notMem _ _ _ j,← hi,o j m]
    exact lip a (reference cfg h.outer ht)
  rw [indicator_of_notMem m,sub_zero,e m,mul_one]
  exact bd _ ((Operation.cells_of_traces pm tr).si.packed t z)

theorem scaled_meter {w z : Cell} (g : 0 ≤ G)
    (b : |f w - f z| ≤ C*‖w-z‖) (p : G*C ≤ α) :
    |G*f w - G*f z| ≤ α*‖w-z‖ := by
  rw [← mul_sub,abs_mul,abs_of_nonneg g]
  exact (mul_le_mul_of_nonneg_left b g).trans
    ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right p (norm_nonneg _)))

def powerCost (s : Sensors) (b : Calibrated) (P : Parameters) :=
  max ((10:ℝ)^20*Fusion.fusionEnergy*max P.rate (cost s b P 1))
    ((10:ℝ)^20*Fusion.keV*max 105000 (alphaCost s b : ℝ))

theorem powerCost_nonneg (s : Sensors) (b : Calibrated) (P : Parameters) :
    0 ≤ powerCost s b P :=
  le_max_of_le_right (mul_nonneg (mul_nonneg (by norm_num) Burn.Operating.joule.le)
    (le_max_of_le_left (by norm_num)))

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
