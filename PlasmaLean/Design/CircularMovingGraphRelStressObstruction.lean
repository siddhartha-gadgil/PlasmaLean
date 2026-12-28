/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialDiagnostics
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionRelease

/-! # Unavoidable post-release pressure change on the protected device -/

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
open scoped NNReal ENNReal RealInnerProductSpace
open StressObstruction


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

/-- Every interior time window contains a nonempty open set of times
with a fixed positive scalar discrepancy on a fixed positive volume
in the pressure collars. The thresholds are local to the window and run. -/
theorem Record.pressure_change (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 10) (lt : u < v) :
    ∃ I : Set ℝ, IsOpen I ∧ I.Nonempty ∧ I ⊆ Ioo u v ∧
      ∃ η V : ℝ, 0 < η ∧ 0 < V ∧ ∀ t ∈ I,
        ENNReal.ofReal V ≤ volume {z | Dilation.back (SI.light*Λ) z ∈ d.W ∧
          z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r t z - scalarSI r 0 z|} :=
  scalar_change r d.wall ⟨hu,lt.le.trans hv⟩ ⟨hu.trans lt.le,hv⟩ lt
    d.field_continuous.measurable he rec.protected_core.positive
    (fun D => (SheetRun.cube_rates ha rfl D).2.2)

/-- On every positive prefix the magnetic and pressure changes can
be observed at the same times. Their spatial exceptional sets need
not overlap. -/
theorem Record.changing_layers (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i) {T : ℝ} (pt : 0 < T) (ten : T ≤ 10) :
    ∃ u v η V : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ T ∧ 0 < η ∧ 0 < V ∧ ∀ t ∈ Ioo u v,
      (0 < volume {z | Dilation.back (SI.light*Λ) z ∈ d.W ∧
        z ∈ collar d.v (SI.light*Λ) (SI.light*23) ∧ r.system.B t z ≠ r.system.B 0 z}) ∧
      ENNReal.ofReal V ≤ volume {z | Dilation.back (SI.light*Λ) z ∈ d.W ∧
        z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
        η < |scalarSI r t z - scalarSI r 0 z|} := by
  obtain ⟨I,q,n,s,h⟩ := rec.layer he pt ten
  obtain ⟨a,b,lt,l⟩ := q.exists_Ioo_subset n
  obtain ⟨ha',hb⟩ := (Ioo_subset_Ioo_iff lt).mp (l.trans s)
  obtain ⟨J,j,k,g,η,V,m,w,f⟩ := rec.pressure_change he ha ha' (hb.trans ten) lt
  obtain ⟨u,v,uv,z⟩ := j.exists_Ioo_subset k
  obtain ⟨hu,hv⟩ := (Ioo_subset_Ioo_iff uv).mp (z.trans (g.trans (l.trans s)))
  exact ⟨u,v,η,V,hu,uv,hv,m,w,fun t ht => ⟨h t (l (g (z ht))),f t (z ht)⟩⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
