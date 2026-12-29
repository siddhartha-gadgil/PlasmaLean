/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinInverseTransport

/-! # Tracking a frozen local source along a characteristic -/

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


namespace Brightness

open Bath.Burn.Rel.Einstein Grey
namespace Tint

open Bath


variable {m : Medium} {q : Space → ℝ} {R t : ℝ} {z v : Space} {S dS : ℝ → ℝ}

/-- The initial mismatch and the residual in the transfer equation
are bounded separately. The comparison need not solve a transfer
equation in the medium through which the ray actually travels. -/
theorem track (h : t ∈ Icc (0:ℝ) 10) (i : |q (z - t • v) - S 0| ≤ R)
    (d : ∀ u ∈ Icc (0:ℝ) 10, HasDerivAt S (dS u) u)
    (a : ∀ u ∈ Icc (0:ℝ) 10, let y := z - (t-u) • v
      |m.emission u y - m.rate u y * S u - dS u| ≤ m.rate u y * R) :
    |ray m q t z v - S t| ≤ R := by
  let x := z - t • v
  let y := fun s : ℝ => x + s • v
  let I := fun s : ℝ => ray m q s (y s) v
  let r := fun s : ℝ => m.rate s (y s)
  let j := fun s : ℝ => m.emission s (y s)
  have e : I 0 = q (z - t • v) := by simp [I,y,x,launch]
  have c : Continuous r :=
    m.ca.comp (show Continuous (fun s : ℝ => (s,y s)) by unfold y; fun_prop)
  have b (s) : HasDerivAt I (j s - r s * I s) s := equation m q s x v
  have w (s) (hs : s ∈ Icc (0:ℝ) 10) : |j s - r s * S s - dS s| ≤ r s * R := by
    unfold j r y x
    rw [ray_point]
    exact a s hs
  have u : I t-S t-R ≤ 0 := by
    apply Grey.barrier (w:=fun s => I s-S s-R) (w':=fun s => j s-r s*I s-dS s)
      c (by linarith only [e,(abs_le.mp i).2]) (fun s hs => ((b s).sub (d s hs)).sub_const _) _ h
    intro s hs
    linarith only [(abs_le.mp (w s hs)).2]
  have b' : S t-I t-R ≤ 0 := by
    apply Grey.barrier (w:=fun s => S s-I s-R) (w':=fun s => dS s-(j s-r s*I s))
      c (by linarith only [e,(abs_le.mp i).1]) (fun s hs => ((d s hs).sub (b s)).sub_const _) _ h
    intro s hs
    linarith only [(abs_le.mp (w s hs)).1]
  have eq : I t = ray m q t z v := by simp [I,y,x]
  exact abs_le.mpr ⟨by linarith only [eq,b'],by linarith only [eq,u]⟩


end Tint

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
