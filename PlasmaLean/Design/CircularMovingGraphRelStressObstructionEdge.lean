/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeAll

/-! # Uniform detection around the entire outer boundary of the protected device -/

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

/-- On one dense Gδ of times, at every positive spatial resolution,
pressure changes are detected simultaneously around the entire outer
boundary. The thresholds and temporal neighborhood are uniform in the
center for each resolution, and can shrink as the resolution changes. -/
theorem Record.active_boundary (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    ∃ T : Set ℝ, IsGδ T ∧ Dense T ∧ ∀ t ∈ T, t ∈ Icc (0:ℝ) 10 →
      ∀ h : ℝ, 0 < h → ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ᶠ w in 𝓝 t,
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core d.v.S d.v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ d.W ∧
          z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r w z - scalarSI r 0 z|} :=
  entire_edge r d.wall d.field_continuous.measurable he rec.protected_core.positive
    (fun D => (SheetRun.cube_rates ha rfl D).2.2)

/-- In each open time window, a fixed spatial resolution permits an
open subinterval of simultaneous pressure change around all edge points. -/
theorem Record.edge_window (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i)
    {a b h : ℝ} (pa : 0 ≤ a) (pb : b ≤ 10) (ab : a < b) (ph : 0 < h) :
    ∃ u v η m : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ 0 < η ∧ 0 < m ∧ ∀ w ∈ Ioo u v,
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core d.v.S d.v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ d.W ∧
          z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r w z - scalarSI r 0 z|} := by
  obtain ⟨T,_,d,q⟩ := rec.active_boundary he ha
  obtain ⟨t,ht,y⟩ := d.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.mpr ab)
  obtain ⟨η,m,j,k,f⟩ := q t y ⟨pa.trans ht.1.le,ht.2.le.trans pb⟩ h ph
  obtain ⟨u,v,x,w⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (isOpen_Ioo.mem_nhds ht) f)
  have l := x.1.trans x.2
  obtain ⟨su,sv⟩ := (Ioo_subset_Ioo_iff l).mp (w.trans inter_subset_left)
  exact ⟨u,v,η,m,su,l,sv,j,k,fun _ hw => (w hw).2⟩

/-- On each positive prefix the simultaneous edge observations can
also be made during magnetic departure. The magnetic discrepancy can
have a different location from the pressure discrepancies. -/
theorem Record.edge_layers (rec : d.Record p o draw E₀ B₀ Z F r)
    (he : 0 < ε) (ha : ∀ i, 0 ≤ α i)
    {T h : ℝ} (pt : 0 < T) (ten : T ≤ 10) (ph : 0 < h) :
    ∃ u v η m : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ T ∧ 0 < η ∧ 0 < m ∧ ∀ w ∈ Ioo u v,
      (0 < volume {z | Dilation.back (SI.light*Λ) z ∈ d.W ∧
        z ∈ collar d.v (SI.light*Λ) (SI.light*23) ∧ r.system.B w z ≠ r.system.B 0 z}) ∧
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core d.v.S d.v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ d.W ∧
          z ∈ collar d.v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r w z - scalarSI r 0 z|} := by
  obtain ⟨I,q,n,s,f⟩ := rec.layer he pt ten
  obtain ⟨a,b,ab,l⟩ := q.exists_Ioo_subset n
  obtain ⟨j,k⟩ := (Ioo_subset_Ioo_iff ab).mp (l.trans s)
  obtain ⟨u,v,η,m,su,uv,sv,p,r,w⟩ := rec.edge_window he ha j (k.trans ten) ab ph
  exact ⟨u,v,η,m,j.trans su,uv,sv.trans k,p,r,fun t ht =>
    ⟨f t (l (Ioo_subset_Ioo su sv ht)),w t ht⟩⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
