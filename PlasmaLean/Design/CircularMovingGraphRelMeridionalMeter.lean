/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridionalUnits

/-! # Passing the uniform kinetic estimate through the observed subsequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Transit.Flux GraphMetric.Cuts

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}



variable (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    {J : Set Space} {B : ℝ × ℝ → Space}


open RelJump
variable {C₀ A K a : ℝ}

def fieldCost (C₀ Z L e R : ℝ) := LaunchCap.observedBudget C₀ 10 Z L e (R+2)

theorem meter_comparison (short : T ∈ Ioo (0:ℝ) 10) (pr : 0 < R)
    (wide : Q ≤ L) (pc : 0 ≤ par.A+10*N) (d : LaunchCap.Bounds w.v w.H C₀)
    (pa : 0 < a) (g : GateBound (chargeUnit ε) a L angle A)
    (pk : 0 ≤ K) (dk : ∀ x, ‖fderiv ℝ (Flux.cap pr) x‖ ≤ K)
    (p : Space) (z u : ℝ) (pu : 0 < u) (uh : u ≤ h) (ph : h ≤ 1) :
    let Z := par.A+10*N
    let e := chargeUnit ε
    let J := fieldCost C₀ Z L e R
    (2*u)⁻¹ * absoluteMeter r T (patch R z u) p ≤
      2*|e| * ((2*h)⁻¹ * meteredAmount r T (patch (R+1) z h) p) +
      rateCost R L Z e (par.loss+Rel.Transfer.Sensors.shift par) N T A K J * √h +
      glancingCost R L Z e T * a := by
  intro Z e J
  have v := (across_limit r short.2.le (patch_compact R z u) p).const_mul ((2*u)⁻¹)
  have l := ((amount_approximation r short.2 (patch_compact (R+1) z h) p).const_mul
    ((2*h)⁻¹)).const_mul (2*|e|)
  refine le_of_tendsto_of_tendsto v ((l.add_const _).add_const _) ?_
  filter_upwards [r.run.sample.mono.tendsto_atTop.eventually r.run.full] with k hk
  let n := r.run.z k
  let y := r.run.run n
  have t : T ≤ y.time := short.2.le.trans_eq hk.symm
  have b : ∀ s ∈ Icc 0 y.time, par.A+s*N ≤ Z := fun s hs => add_le_add_right
    (mul_le_mul_of_nonneg_right (hs.2.trans y.le) y.source.safe.growth) _
  refine pulse_comparison y.pulse pr pu uh ph ⟨short.1.le,t⟩ short.2.le pc
    (fun _ i => b _ (Icc_subset_Icc_right t i)) wide
    (fun _ i => y.support _ (Icc_subset_Icc_right t i)) pa (r.run.pos n) g pk dk z p ?_
  intro s _
  exact (d.observed y.nominal (r.run.unit n) (r.run.le n) y.background y.pulse.evolution
    pc b y.support p (R+2) (by positivity) s).trans
      (budget_mono d.pos pc y.pos.le y.le _ _ _)
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
