/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastOccupyBand

/-! # Uniform transverse stock in each homogeneous zone -/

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
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

namespace Occupy
open scoped Pointwise
open WallDiffusion

variable {A B D U : Set Space} {i : Fin 4} {t K : ℝ} {n : Space}

variable {a : Preparation} {N R E : ℝ}

/-- Both fuel populations, electrons and thermal ash are present after one second. -/
theorem stock (z : Zone a c N) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    0.001 ≤ (speciesLaw z i.castSucc.castSucc t).real univ := by
  have j : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  rw [Operation.population z j i]
  obtain ⟨d,tr,s,e⟩ := z.particle_counts j
  have lo := z.burn_floor j
  have hi := z.burn_cap j
  have f := z.transfer_scaled j
  change 3 * z.s.fast t ≤ 0.00652*N at f
  have u := (z.emissions j).1
  change (z.helium t).real univ + (z.s.burn t - z.s.fast t) = z.s.burn t at u
  have mn := mul_le_mul z.density.1 ht.1 zero_le_one
    (le_trans (by norm_num : (0:ℝ) ≤ 0.9) z.density.1)
  have mx := mul_le_mul z.density.2 ht.2 j.1 zero_le_one
  fin_cases i
  · change 0.001 ≤ (z.deuterons t).real univ
    linarith only [d,hi,mx]
  · change 0.001 ≤ (z.tritons t).real univ
    linarith only [tr,hi,mx]
  · change 0.001 ≤ (z.electrons j).real univ
    linarith only [e]
  change 0.001 ≤ (z.slow t).real univ
  linarith only [u,s,f,lo,mn,z.density.2]


theorem Band.stock {z : Zone a c N} (m : Band n R E B)
    (q : (inventory z).Cover E R) (i : Fin 4) (ht : t ∈ Icc (1:ℝ) 10) :
    0.0005 ≤ ∫ p in B, value (inventory z).profile t (i.castSucc.castSucc,p) := by
  have u : t ∈ Icc (0:ℝ) 10 := ⟨zero_le_one.trans ht.1,ht.2⟩
  let j := i.castSucc.castSucc
  let P := inventory z j
  let f := fun p => value (inventory z).profile t (j,p)
  have e := P.eval t u (fun _ => 1) measurable_const
  rw [integral_const,smul_eq_mul,mul_one] at e
  simp only [mul_one] at e
  have a₀ := Occupy.stock z i ht
  have l : 0.0009 ≤ ∫ p, f p := by
    change 0.0009 ≤ ∫ p, N * P.f t p
    rw [integral_const_mul]
    apply le_trans (show (0.0009:ℝ) ≤ 0.9 * 0.001 by norm_num)
    exact mul_le_mul z.density.1 (a₀.trans_eq e.symm) (by norm_num) (density_nonneg z)
  have fi : Integrable f := ((P.smooth_at t).continuous.const_mul N).integrable_of_hasCompactSupport
    ((P.compact_at t).mul_left (f:=fun _ => N))
  let S := closedBall (0:Space) R
  have v : MeasurableSet (S \ B) := measurableSet_closedBall.diff m.meas
  have d : Integrable ((S \ B).indicator (fun _ => |E|)) volume :=
    (integrable_indicator_iff v).2 (integrableOn_const (((measure_mono
      (show S \ B ⊆ S from sdiff_subset)).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne))
  have c : (∫ p, f p - B.indicator f p) ≤ ∫ p, (S \ B).indicator (fun _ => |E|) p := by
    apply integral_mono (fi.sub (fi.indicator m.meas)) d
    intro p
    change f p - B.indicator f p ≤ (S \ B).indicator (fun _ => |E|) p
    by_cases b : p ∈ B
    · simp [b]
    by_cases k : p ∈ S
    · simpa [b,k,f] using (q.density t u (j,p)).2.trans (le_abs_self E)
    have x : f p = 0 := q.support t u (j,p) k
    simp [b,k,x]
  rw [integral_sub fi (fi.indicator m.meas),integral_indicator m.meas,integral_indicator v] at c
  change 0.0005 ≤ ∫ p in B, f p
  linarith only [l,c.trans m.discard]

end Occupy

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
