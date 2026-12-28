/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupTrace

/-! # Closed-time essential supremum stability on the prescribed stellarator family -/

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

namespace Supremum

open Rel.Transfer.Sensors (shift)
variable {X C C₀ : ℝ}


/-- One constant for all launch perturbations, all matching interior balls
and all representatives of the kinetic trace. The spatial and velocity
near-everywhere quantifiers follow the time, including the terminal time. -/
theorem strong (ch : Continuous H) (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (pl : Q ≤ L) (sg : Pulse.Sample.Singular L rate)
    (h : ∀ i, Measurable (rate i)) (N e : ℝ)
    (p : 0 ≤ P.A+10*N) (ref : ReferenceCell a s P 10 L Y V')
    (box : ∀ t ∈ Icc (0:ℝ) 10, Box (P.A+10*N) (V' t)) :
    ∃ Z > 0, ∀ᶠ Λ : ℝ in atTop, ∀ {x : Rel.Kernel.Zone a c 1}
      {y : Rel.Kernel.Zone a c 0.9} {P₀ R tol d J : ℝ} {b : Space} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol), 0 ≤ tol → d+10 < J →
      (∀ z : Phase, z.1 ∈ ball b J →
        particles x y 1 (scaledInner v Λ) (scaledOuter v Λ) z = value Y 0 z.2) →
      closedBall b (J+1) ⊆ Dilation.back Λ ⁻¹' away v →
      ∀ u, Traced r u → ∀ t ∈ Icc (0:ℝ) 10,
        ∀ᵐ z ∂volume.restrict (ball b d),
          Close (u t z) (V' t) (Z*(tol*P.A)) ∧
          ‖u t z-V' t‖ ≤ Species.μ.real (allSlots L)*(Z*(tol*P.A)) := by
  obtain ⟨Z,pz,g⟩ := actual (c:=c) bd wall pl sg h N e p ref box
  refine ⟨Z,pz,?_⟩
  filter_upwards [g] with Λ g x y P₀ R tol d J b pt r ht room hit clear u tr t j
  have pa := P.hA
  have a (n : ℕ) := (g r ht room hit clear n).trace ref p ch sg tr (by positivity) t j
  filter_upwards [ae_all_iff.mpr a] with w hw
  have l : Tendsto (fun n : ℕ => Z*(tol*P.A+(1/2)^n)) atTop (𝓝 (Z*(tol*P.A))) := by
    have v := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa using (v.const_add (tol*P.A)).const_mul Z
  have k : Close (u t w) (V' t) (Z*(tol*P.A)) := by
    filter_upwards [ae_all_iff.mpr hw] with y d
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds l d
  exact ⟨k,k.one (tr.support t w) (ref.cap t j)⟩

end Supremum

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
