/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossBallSI

/-! # Arbitrarily large gross fractions on positive labels of the same run -/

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


namespace Device
open Real Gross



variable {tol : ℝ}

variable {τ b c ε : ℝ} {d : Device τ b}

variable {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    {r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol}

variable {B : Set Space} {lo hi E₀ B₀ Z F : ℝ}
    {p : PulsePlan x y (core d.v.R d.v.z) (core d.v.S d.v.w) d.W B lo hi C Λ}
    {o : Observation p.U (Dilation.back (SI.light*Λ) ⁻¹' d.W) 10 ε
      (MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)}
    {draw : ℝ≥0}

variable {frac joules : ℝ}


variable {u : Space} {w : ℝ}

/-- On this fixed plan and trajectory, every sufficiently small radius
gives a genuine positive label below any prescribed cutoff, with gross
flux exceeding any prescribed multiple of that label's own initial
deuterium, tritium and electron populations. This is a statement about
absolute flux, allowing repeated crossings. -/
theorem Record.tiny_labels (rec : d.Record p o draw E₀ B₀ Z F r)
    (a : d.Fits u w) (m : d.RoundMarkers u w Λ p.E p.U) (M : ℝ) {j : ℝ} (pj : 0 < j) :
    let z := (SI.light*Λ) • u
    ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      let A := ball z ρ
      let q := volume.real A / volume.real p.E
      let X := sphereChart z ρ
      0 < ρ ∧ q ∈ Ioc (0:ℝ) 1 ∧ q < j ∧ p.U q = A ∧
      frontier (p.U q) = X '' angularCell ∧ Flat r.system X (Gross.phase x) ∧
      ∀ i, 0 < population r.input.state.signals (p.U q) i ∧
        population r.input.state.signals (p.U q) i = ρ^3 * initial (ball 0 1) i ∧
        M * population r.input.state.signals (p.U q) i < amount x X (position i) (fun _ => 1) I := by
  intro z
  have pl := rec.protected_core.positive
  have pd := mul_pos light_pos pl
  have t : π ∈ Ioo (0:ℝ) (2*π) := ⟨pi_pos,by linarith [pi_pos]⟩
  have f := chart_large x spherePoint sphere_smooth (π,π) ⟨t,t⟩ sphere_normal (ball 0 1) M
  filter_upwards [Ioc_mem_nhdsGT (mul_pos pd a.radius), small_labels z p.E pj,f] with ρ h k l
  intro A q X
  obtain ⟨e,g,v⟩ := rec.si_ball a m h
  refine ⟨h.1,e,k,g,?_⟩
  rw [show p.U q = A from g]
  refine ⟨sphere_boundary z h.1, flat r pl
    ((sphere_range z h.1).trans (frontier_subset_closure.trans v)),?_⟩
  intro i
  have eq := resize_ball z h.1
  have b := launch_resize r h.1 pl measurableSet_ball (eq.subset.trans (subset_closure.trans v)) i
  rw [eq] at b
  have p := initial_pos (ball_volume_pos (0:Space) zero_lt_one) i
  refine ⟨(mul_pos (pow_pos h.1 3) p).trans_eq b.symm,b,?_⟩
  unfold X A sphereChart
  rw [b,amount_resize]
  exact l i

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
