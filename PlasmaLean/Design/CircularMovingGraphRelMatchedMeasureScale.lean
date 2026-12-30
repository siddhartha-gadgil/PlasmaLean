/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureOutput

/-! # Uniform radius for the power ledger and all cuts containing the pressure terms -/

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


theorem pulse_pos (v : Device τ β) : 0 < Stability.pulseVolume v.v := by
  obtain ⟨z,hz⟩ := v.inhabited
  exact Stability.pulseVolume_pos ⟨z,v.pair.inside
    (subset_closure (v.pair.nest (subset_closure hz)))⟩

def minimumScale (b : Family J x e M 10) (y : Zone v.a c 0.9)
    (hi : Rel.Collision.A+7000 ≤ F) (C : ℝ) :=
  price b y hi*C / Stability.pulseVolume v.v

theorem large_stock (pl : 0 < Λ) (l : minimumScale b₀ y hi C < Λ)
    {D : Set Space} (k : scaledOuter v.v Λ ⊆ D) :
    price b₀ y hi*(C*Λ^2) < referenceStock v Λ D := by
  rw [referenceStock_full v pl k]
  have z := (div_lt_iff₀ (pulse_pos v)).mp l
  have h := mul_lt_mul_of_pos_right z (pow_pos pl 2)
  linarith only [h]

include g in
theorem Radials.output (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ (C*Λ^2)) (l : minimumScale b₀ y hi C < Λ)
    {D : Set Space} (k : scaledOuter v.v Λ ⊆ D) (m : MeasurableSet D) :
    Accounts.Output v.a.p b₀.P U (Dilation.back Cuts.SI.light ⁻¹' D) :=
  Accounts.output (g.productive d tr h (large_stock d.length l k)) m

/-- Simultaneous statements for the entire device and all cuts with
sufficient nominal electron stock. In particular both the released
and deposited powers here use every point of space. -/
structure Production (b : Family J x e M 10) (y : Zone v.a c 0.9)
    (hi : Rel.Collision.A+7000 ≤ F) (U : ℝ → Space → Cell) (Λ B : ℝ) : Prop where
  paid : Setup.Paid U
  budget : Setup.Budget U Λ
  full : Accounts.Output v.a.p b.P U univ
  stock : |Setup.particles U 2 - Accounts.unit*(Λ^3*Stability.pulseVolume v.v)| ≤
    Accounts.unit*B
  cuts : ∀ D : Set Space, MeasurableSet D → price b y hi*B < referenceStock v Λ D →
    Accounts.Output v.a.p b.P U (Dilation.back Cuts.SI.light ⁻¹' D)
  large : ∀ D : Set Space, MeasurableSet D → scaledOuter v.v Λ ⊆ D →
    Accounts.Output v.a.p b.P U (Dilation.back Cuts.SI.light ⁻¹' D)
  events : ∀ t ∈ Icc 0 10,
    |Accounts.events v.a.p b.P U univ t - Accounts.unit*(Λ^3*Stability.target v.v x y t)| ≤
      Accounts.unit*(eventPrice b hi*B*t)
  deposition : ∀ t ∈ Icc 0 10,
    |Accounts.deposited v.a.p U univ t - Accounts.unit*referenceHeat x y Λ univ t| ≤
      Accounts.unit*(depositPrice b hi*B*t)

include g in
theorem Radials.production (tr : Trace d.profile d.evolution U)
    (h : Compared U x y Λ (C*Λ^2)) (l : minimumScale b₀ y hi C < Λ) :
    Production b₀ y hi U Λ (C*Λ^2) := by
  have q := subset_univ (scaledOuter v.v Λ)
  refine ⟨Setup.paid (d:=d) tr,Setup.budget (d:=d) tr,g.output d tr h l q MeasurableSet.univ,
    ?_,fun _ m j => Accounts.output (g.productive d tr h j) m,
    fun _ m k => g.output d tr h l k m,?_,?_⟩
  · have c := h.measuredStock d.length (readable d.profile d.evolution tr 0) univ
    rw [referenceStock_full v d.length q] at c
    erw [← Accounts.electrons_all,Accounts.electrons_eq (E₀:=univ) MeasurableSet.univ,
      ← mul_sub,abs_mul,abs_of_pos Accounts.unit_pos]
    exact mul_le_mul_of_nonneg_left c Accounts.unit_pos.le
  · intro t ht
    have c := g.burn d tr h ht univ
    rw [reference_outer x y d.length _ q] at c
    erw [Accounts.events_eq (E₀:=univ) MeasurableSet.univ,← mul_sub,abs_mul,
      abs_of_pos Accounts.unit_pos]
    exact mul_le_mul_of_nonneg_left c Accounts.unit_pos.le
  intro t ht
  erw [Accounts.deposited_eq (E₀:=univ) MeasurableSet.univ,← mul_sub,abs_mul,
    abs_of_pos Accounts.unit_pos]
  exact mul_le_mul_of_nonneg_left (g.alpha_energy d tr h ht univ) Accounts.unit_pos.le

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
