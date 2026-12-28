/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinHistory

/-! # Conditional segment draws over the current point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ProbabilityTheory

variable {Z Y : Type} [MeasurableSpace Z] [MeasurableSpace Y]
    {α β χ σ ν : Measure Z} {μ : Measure Y} {s e : Y → Z}
variable {K : Kernel Z (Y × Bool)}
variable {y₀ : Y}
variable {P : Measure (Trail Z Y)}

def draw (K : Kernel Z (Y × Bool)) (P : Measure (Trail Z Y)) :=
  P ⊗ₘ K.comap Prod.fst measurable_fst

def point (p : Trial Z Y) := (p.1.1,p.2)

theorem point_meas : Measurable (point (Z:=Z) (Y:=Y)) :=
  measurable_fst.fst.prodMk measurable_snd

variable [IsMarkovKernel K] [SFinite P]

theorem draw_history : (draw K P).fst = P := Measure.fst_compProd _ _

theorem draw_point : (draw K P).map point = P.fst ⊗ₘ K := by
  ext U h
  rw [Measure.map_apply point_meas h,draw,
    Measure.compProd_apply (h.preimage point_meas),Measure.compProd_apply h,Measure.fst,
    lintegral_map (Kernel.measurable_kernel_prodMk_left h) measurable_fst]
  rfl

theorem draw_segment : (draw K P).snd = (P.fst ⊗ₘ K).snd := by
  rw [← draw_point]
  exact (Measure.snd_map_prodMk measurable_fst.fst measurable_snd).symm

theorem draw_mark (m : Measurable e) {U : Set (Y × Bool)} (b : MeasurableSet U) :
    (((draw K P).restrict (Prod.snd ⁻¹' U)).map (extend e)).fst =
      (((P.fst ⊗ₘ K).snd.restrict U).fst).map e := by
  rw [← draw_segment,Measure.snd,Measure.restrict_map measurable_snd b,
    Measure.fst,Measure.map_map measurable_fst (extend_meas m),
    Measure.fst,Measure.map_map measurable_fst measurable_snd,
    Measure.map_map m (measurable_fst.comp measurable_snd)]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Gross.Join
