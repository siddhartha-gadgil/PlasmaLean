/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinSectorTest

/-! # Paying for the measured low-field sector independently of the global peak -/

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

open Bath.Burn.Rel.Einstein Grey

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

open Bath
variable {ρ M t χ : ℝ} {G : Space → ℝ}




open Axis

theorem Record.sector_budget (rec : d.Record p o draw E₀ B₀ Z F r)
    (env : MagneticEnvelope d ε ρ Λ M G)
    (a : SlowlyVarying ρ Λ G) (large : 20/(ρ/2) ≤ Λ)
    (low : ‖magneticUnit ε • d.v.field d.H (circle 0)‖ ≤ 4974) :
    d.SectorTest r ρ G (Brightness.transfer x.control sectorCount env.continuous)
      p (o.history r) := by
  have w := edges (m:=4) (M:=5000^2) (by norm_num) (by norm_num)
  have v := sector_count.1
  have i := sector_count.2
  have j := fun z (hz : z ∈ sector ρ Λ G) =>
    Brightness.reserve env.continuous v env.lower a (env.sector_sub hz) x i
  have sub : sectorPast ρ Λ G ⊆ axisTube ρ Λ := inter_subset_left.trans env.interior_sub
  have f {t} (ht : t ∈ Icc (0:ℝ) 10) {z} (hz : z ∈ sectorPast ρ Λ G) {S}
      (b : Fundamental (‖r.system.B t z‖^2) S) :
      Band (lowEdge 4) (highEdge (5000^2)) S := by
    apply b.band (by norm_num)
    rw [← env.agrees r rec.protected_core.undisturbed t ht z (sub hz)]
    exact ⟨env.lower z,(show G z < 5000^2 from hz.2).le⟩
  refine ⟨env.sector_positive low,?_,?_,Brightness.controlled x.control env.continuous v env.lower,
    ?_,rec.fund env.cone.outer (Brightness.allowed v x i),?_,j⟩
  · intro t ht z hz v hv
    exact ⟨rec.local_band env sectorCount ht (env.sector_sub hz) hv,
      fun _ hu => env.sector_ray a large ht hu hz hv⟩
  · intro t ht z hz
    exact ⟨env.agrees r rec.protected_core.undisturbed t ht z (sub hz),
      Fundamental.exists _,fun h => f ht hz h⟩
  · intro q t ht
    filter_upwards [ae_restrict_mem env.sectorPast_open.measurableSet,
      ae_restrict_of_ae_restrict_of_subset sub (rec.band_read env sectorCount ht),
      ae_restrict_of_ae_restrict_of_subset sub (rec.band_heat env w.1.le w.2 ht)]
      with z hz observed heat
    exact ⟨observed.2.1,observed.2.2,fun h => heat (f ht hz h)⟩
  intro q t ht
  filter_upwards [ae_restrict_mem env.sector_open.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (env.sector_pass.trans sub) (rec.band_read env sectorCount ht)]
    with z hz observed
  refine ⟨⟨?_,?_⟩,Brightness.stock_agrees w.1.le w.2 _ _ _ _⟩
  · dsimp only
    exact le_trans (by norm_num) ((j z hz).2.2 t ht).2.2.2.1.le
  unfold Gyro.Balance
  convert x.book.thermal t ht using 1
  · rfl
  dsimp only
  rw [observed.2.1,Medium.returned,Medium.loss]
  ring


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
