/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyAmount
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTinyRegular

/-! # Failure of uniform gross fractions over arbitrary regular cuts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Gross

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Spatial

variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
  {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem launch_resize {A : Set Space} {u : Space} {d : ℝ} (pd : 0 < d) (pl : 0 < Λ) (ma : MeasurableSet A)
    (sub : resize u d '' A ⊆ quietCore v (SI.light*Λ)) (i : PulseSpecies) :
    population r.input.state.signals (resize u d '' A) i =
      d^3 * initial A i := by
  have z : (0:ℝ) ∈ I := by norm_num [I]
  have eq : r.input.state.signals.count i 0 =ᵐ[volume.restrict (resize u d '' A)]
      fun _ => 10^20*launchShare i := by
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) (quiet x r pl z)] with y h
    have f : r.system.Fixed x z y := fun j => (h j).trans (phase_eq x j z)
    change (r.system.u (position i)).number 0 y = _
    rw [f.number,SI.System.launch_number,mul_one]
  rw [population,Cuts.mass,integral_congr_ae eq,setIntegral_const,smul_eq_mul,
    resize_volume u pd ma,initial,mul_assoc]

/-- Arbitrary auxiliary cuts, without a restriction to the pulse plan.
For any threshold the same small geometric copies exceed it for
deuterium, tritium and electrons, on this single fixed trajectory. -/
theorem tiny {X Y : ℝ → ℝ → ℝ} {A : Set Space} (e : EmbeddedTorus X Y)
    (reg : Regular A) (pos : 0 < volume.real A) (f : frontier A = range (torusMap X Y))
    (pl : 0 < Λ) {u : Space} (hu : u ∈ quietCore v (SI.light*Λ)) (M : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let T := resize u d '' A
      let F := resize u d ∘ torusMap X Y
      0 < d ∧ Regular T ∧ closure T ⊆ quietCore v (SI.light*Λ) ∧ frontier T = range F ∧
      Flat r.system F (phase x) ∧
      ∀ i, 0 < population r.input.state.signals T i ∧
        population r.input.state.signals T i = d^3 * initial A i ∧
        M * population r.input.state.signals T i < amount x F (position i) (fun _ => 1) I := by
  have o := quiet_open v (mul_pos light_pos pl)
  have p : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  filter_upwards [p,eventually_inside reg.bd.closure o hu,large_fraction x e A M] with d pd s k
  intro T F
  have eq : frontier T = range F := by
    unfold T F
    rw [resize_frontier _ pd,f,range_comp]
  have sub : closure T ⊆ quietCore v (SI.light*Λ) :=
    ((resizeMap u pd).image_closure A).symm.subset.trans s
  refine ⟨pd,regular u pd reg,sub,eq,flat r pl (eq.symm.subset.trans
    (frontier_subset_closure.trans sub)),?_⟩
  intro i
  have a := launch_resize r pd pl reg.op.measurableSet (subset_closure.trans sub) i
  refine ⟨(mul_pos (pow_pos pd 3) (initial_pos pos i)).trans_eq a.symm,a,?_⟩
  unfold F
  rw [a,amount_resize]
  exact k i

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
