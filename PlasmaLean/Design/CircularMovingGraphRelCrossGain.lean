/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossDebit

/-! # A local yield ratio charging all incident light without export credit -/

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

open Conduction

open Grey Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}



open PhotonCost

variable {D : Set Space} {A : ℝ}

/-- The ten-second measured fusion energy of this region alone pays
for its preparation, its full auxiliary startup and every incident
photon. A common multiplicative conversion to joules cancels. -/
theorem Record.gain_with_inward_light (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G) (pχ : 0 < χ)
    (w : ControlVolume ρ D A) (big : 1 ≤ SI.light*Λ) (hc : P.c = c) (hq : P.q = 0.01)
    (cost : 2*A*(32*χ+52*χ^2)*10/(volume.real D*Λ) < 0.1 - 64*M*χ) :
    let T := Dilation.back (SI.light*Λ) ⁻¹' D
    let m := medium x.control pχ env.continuous
    let u := localInput r.system x m χ 10 T
    let j := cumulative r.cells (Operation.events d.a.p P) T 10
    0 < u ∧ 819.9/50.1 < 17589*j/u ∧ 17589*j/u < Rel.Q*j/u := by
  intro T m u j
  have ht : (10:ℝ) ∈ Retain.I := by norm_num [Retain.I]
  obtain ⟨_,sub,_,pos⟩ := w.located env.cone.outer.radius big
  obtain ⟨lo,hi⟩ := rec.including_imports env pχ w big ht cost
  have pu : 0 < u := lt_of_lt_of_le (mul_pos pos (by norm_num)) lo
  have e : j = volume.real T * x.s.burn 10 :=
    count_reading r env.cone.outer.scale (sub.trans env.cone.inner.quiet) hc hq ht
  have k := x.gain_pair
  have a : 819.9 < 17589*x.s.burn 10 := by linarith only [k.1]
  have b : 17589*x.s.burn 10 < Rel.Q*x.s.burn 10 := by linarith only [k.2]
  refine ⟨pu,(lt_div_iff₀ pu).mpr ?_,(div_lt_div_iff_of_pos_right pu).mpr ?_⟩
  · rw [e]
    change u < volume.real T * 50.1 at hi
    linarith only [hi,mul_lt_mul_of_pos_left a pos]
  rw [e]
  linarith only [mul_lt_mul_of_pos_left b pos]

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
