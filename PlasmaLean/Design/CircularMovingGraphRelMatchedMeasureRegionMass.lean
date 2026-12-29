/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureUnit
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureRegions

/-! # Measured phase error on any subregion of a single sharp phase -/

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


variable (g : Benchmark v s P 10 L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e 10 p P P₀ R N Q L s rate a.data.total 10)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap

open Pulse.Transport Pulse.Every
open Column.Sheet
open Stability (slabMeasure homogeneous slab_finite homogeneous_lp expanded AtTime CellsClose)
variable {D₀ : Set Space} {U : ℝ → Space → Cell}


def cellCap (M L : ℝ) := Species.μ.real (allSlots L) * M

theorem cellCap_le {M : ℝ} {u : Cell} (b : Box M u) (k : confined L u) :
    ‖u‖ ≤ cellCap M L := by
  rw [L1.norm_eq_integral_norm,← setIntegral_eq_integral_of_ae_compl_eq_zero
    (s:=allSlots L) (by
      filter_upwards [k] with x hx n
      rw [hx (fun m => n ⟨mem_univ _,m⟩),norm_zero])]
  apply le_trans (b:=∫ _ in allSlots L, M ∂Species.μ)
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (integrableOn_const (allSlots_finite L)) ?_
    filter_upwards [ae_restrict_of_ae b] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2
  rw [setIntegral_const,smul_eq_mul,cellCap]

def layerCap (P : Parameters) (N L : ℝ) := 2 * cellCap (P.A+10*N) L

theorem layer_nonneg (p : 0 ≤ P.A+10*N) (L : ℝ) :
    0 ≤ layerCap P N L :=
  mul_nonneg (by norm_num) (mul_nonneg measureReal_nonneg p)

theorem Benchmark.region_mass (d : 0 < D) (l : 1 ≤ Λ)
    (h₀ : 0 ≤ P.A+10*N) (sg : Sample.Singular L rate) (tr : Trace a m U)
    (band : volume.real (transitionZone v w Λ) ≤ B*(w+13)*Λ^2)
    (t : ℝ) (ht : t ∈ Icc 0 10) (m₀ : Box (P.A+10*N) (V t))
    {Ω : Set Space} (o : MeasurableSet Ω) {Z : ℝ} (pz : 0 ≤ Z)
    (j : Ω ⊆ closedBall (0:Space) (Λ * Z))
    (e₀ : ∀ b ∈ Ω, value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • b))) :
    let C₀ := fullCost (unitCost x Rₘ D L g.factor) B Z (layerCap P N L)
    IntegrableOn (fun z => ‖U t z - V t‖) Ω ∧
    (∫ z in Ω, ‖U t z - V t‖) ≤ C₀ * (w+13) * Λ^2 := by
  have sm : StronglyMeasurable (U t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  refine integrate_region l pw pz (unit_nonneg ..) (layer_nonneg h₀ _) _
    (fun _ => norm_nonneg _) (sm.sub stronglyMeasurable_const).norm.measurable ?_ band o j
    (fun b hb f => g.unit_mass a m d f (e₀ b hb) h₀ sg tr t ht)
  intro z
  rw [layerCap,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (cellCap_le (tr.box t z) (tr.support t z)) (cellCap_le m₀ (g.ref.cap t ht)))

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
