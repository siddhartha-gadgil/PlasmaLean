/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRelease

/-! # An explicit length threshold for gain at the measured electron count -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : (0:ℝ) ≤ 10}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}

open Column SheetRun
open Rel.Transfer (Sensors)
variable {M F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
  {W : Set Space} {S₀ : ℝ → Ray.MatrixField} {b₀ : Family J x e M 10}

open Rel.Transfer PhaseData

variable (g : Radials b₀ y L hi)
variable (d : BalancedPulse b₀ W S₀ w Λ L F hi rate)
variable {t : ℝ}


def reserve (x : Zone v.a c 1) (y : Zone v.a c 0.9) :=
  17589*Stability.target v.v x y 10 - 16.398*(50*Stability.pulseVolume v.v)

theorem reserve_pos (x : Zone v.a c 1) (y : Zone v.a c 0.9) : 0 < reserve x y := by
  obtain ⟨z,hz⟩ := v.inhabited
  have m : (core v.v.R v.v.z).Nonempty :=
    ⟨z,v.pair.inside (subset_closure (v.pair.nest (subset_closure hz)))⟩
  exact sub_pos.mpr (Stability.target_strict m x y)

def threshold (x : Zone v.a c 1) (y : Zone v.a c 0.9) (C K : ℝ) :=
  (16.398*(50*C)+17589*(K*C*10))/reserve x y

theorem above_threshold {Y D : ℝ} (pl : 0 < Λ)
    (l : threshold x y C K < Λ)
    (e : |D-Stability.pulseVolume v.v| ≤ C/Λ)
    (z : |Y-Stability.target v.v x y 10| ≤ K*C*10/Λ) :
    16.398*(50*D) < 17589*Y := by
  have r := (div_lt_iff₀ (reserve_pos x y)).mp l
  unfold reserve at r
  have a := (le_div_iff₀ pl).mp (abs_le.mp e).2
  have b := (le_div_iff₀ pl).mp (neg_le.mp (abs_le.mp z).1)
  exact lt_of_mul_lt_mul_right (by nlinarith only [a,b,r]) pl.le

include g in
theorem Radials.gain (tr : Trace d.profile d.evolution U) (h : Compared U x y Λ (C*Λ^2))
    (l : threshold x y C (eventPrice b₀ hi) < Λ) :
    16.398*(50*Stability.electrons U Λ) < 17589*Stability.released v.v Λ v.a.p b₀.P U 10 :=
  above_threshold d.length l
    (h.electrons d.length (readable d.profile d.evolution tr 0))
    (g.released d tr h (by norm_num : (10:ℝ) ∈ Icc 0 10))

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
