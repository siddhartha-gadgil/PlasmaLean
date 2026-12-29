/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureSI

/-! # Gross energy ratio and the short-prefix helium margin in SI units -/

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

open Cuts
namespace Accounts
variable {b : Calibrated} {E₀ : Set Space}


/-- The gain uses only events registered inside the cut. The input here
is the 50 keV allocation per initial electron in the same cut. -/
structure Output (b : Calibrated) (P : Parameters) (U : ℝ → Space → Cell)
    (E : Set Space) : Prop where
  positive : 0 < electrons U E
  gain : 16.398 < 17589*events b P U E 10 / (50*electrons U E)
  reserve : ∀ t ∈ Icc 0 10,
    0.00004*electrons U E*t ≤ 3500*events b P U E t - deposited b U E t

theorem output (k : Productive b P U E₀) (m : MeasurableSet E₀) :
    Output b P U (Dilation.back SI.light ⁻¹' E₀) := by
  refine ⟨by rw [electrons_eq m]; exact mul_pos unit_pos k.stock,?_,?_⟩
  · rw [events_eq m,electrons_eq m,mul_left_comm (17589:ℝ),mul_left_comm (50:ℝ),
      mul_div_mul_left _ _ unit_pos.ne']
    exact k.gain
  intro t ht
  rw [events_eq m,electrons_eq m,deposited_eq m,mul_left_comm (0.00004:ℝ),
    mul_left_comm (3500:ℝ),mul_assoc unit,← mul_sub]
  exact mul_le_mul_of_nonneg_left (k.reserve t ht) unit_pos.le

theorem Output.reserve_energy (k : Output b P U E₀) (ht : t ∈ Icc 0 10) :
    0.00004*Fusion.keV*electrons U E₀*t ≤
      3500*Fusion.keV*events b P U E₀ t -
        (∫ s in (0:ℝ)..t, mass E₀ (Operation.powers b P U).alpha s) := by
  rw [alpha_eq]
  linarith only [mul_le_mul_of_nonneg_left (k.reserve t ht)
    (show 0 ≤ Fusion.keV by norm_num [Fusion.keV])]

theorem Output.energy_gain (k : Output b P U E₀) :
    16.398 < (∫ s in (0:ℝ)..10, mass E₀ (Operation.powers b P U).release s) /
      (50*Fusion.keV*electrons U E₀) := by
  have p : 0 < Fusion.keV := by norm_num [Fusion.keV]
  rw [release_eq,mul_comm (17589:ℝ),mul_comm (50:ℝ),mul_assoc Fusion.keV,
    mul_assoc Fusion.keV,mul_div_mul_left _ _ p.ne']
  exact k.gain

theorem electrons_all :
    electrons U univ = Setup.particles U 2 := by rw [electrons,setIntegral_univ,Setup.particles]

theorem Output.funded (k : Output b P U univ) (paid : Setup.Paid U) :
    16.398 < (∫ s in (0:ℝ)..10, mass univ (Operation.powers b P U).release s) /
      (Setup.kinetic U + ∫ z, Setup.localLoss U z) := by
  rw [paid.total,← electrons_all]
  exact k.energy_gain

theorem Output.strict_reserve (k : Output b P U E₀) (ht : t ∈ Ioc 0 10) :
    deposited b U E₀ t < 3500*events b P U E₀ t :=
  sub_pos.mp ((mul_pos (mul_pos (by norm_num) k.positive) ht.1).trans_le
    (k.reserve t (Ioc_subset_Icc_self ht)))

end Accounts

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
