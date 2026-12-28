/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossRoundScale

/-! # Common SI observation on the continuum of round cuts -/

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


namespace Gross

variable {X Y A O E B W : Set Space} {U : ℝ → Set Space} {q : Space} {R : ℝ}

theorem round_plans {a : Rel.Kernel.Preparation} {c : ℝ} (ha : a.Sharp)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9)
    (m : Markers X Y A) (pr₀ : 0 < R) (br : ball q R ⊆ X)
    (bv : volume.real (ball q R) < volume.real X) (i : Regular A) (o : Regular O) (ao : A ⊆ O)
    (ma : volume.real A < volume.real O) (w : IsOpen W) (sub : closure O ⊆ W) :
    ∃ B, Regular B ∧ closure B ⊆ A ∧ ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧
      ∀ C : ℝ, ∀ᶠ Λ : ℝ in atTop, ∃ p : PulsePlan x y A O W B lo hi C Λ,
        Anchors ((fun z : Space => (SI.light*Λ) • z) '' X)
          ((fun z : Space => (SI.light*Λ) • z) '' Y)
          (Dilation.back (SI.light*Λ) ⁻¹' A) p.E p.U ∧ RoundCuts ((SI.light*Λ) • q) (SI.light*Λ*R) p.E p.U := by
  obtain ⟨px,xy,ya⟩ := m.growth i
  have pa := (px.trans xy).trans ya
  obtain ⟨B,b,ba,lo,hi,p,l,obs⟩ := observations m pr₀ br bv i o ao ma w sub
  have pr : 0 ≤ SI.light*13 := mul_nonneg Spatial.light_pos.le (by norm_num)
  obtain ⟨D,_,tube⟩ := common_tube i o b ba ao (show 0 < SI.light*13 + 2 by linarith)
  refine ⟨B,b,ba,lo,hi,p,l,fun C => ?_⟩
  let M := max 20 (max D (SI.System.envelope C))
  have pm : 20 ≤ M := le_max_left _ _
  have md : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have mc : SI.System.envelope C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have g : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have tr := eventual_measured (W:=W) (B:=B) (C:=hi) i o pa ma p pm
  have grid := grid_clearance (B:=B) (C:=hi) i o pa ma w sub p _ pr
  filter_upwards [g.eventually obs,g.eventually tube,g.eventually tr,g.eventually grid]
    with Λ op cov test place
  obtain ⟨E,U,n,exactCuts,rd⟩ := op
  obtain ⟨bad,t⟩ := cov
  obtain ⟨⟨k,j⟩,cp,h⟩ := place E U n
  have size := t.size.trans (mul_le_mul_of_nonneg_right md (sq_nonneg _))
  have read : Readout n.cuts k (Dilation.back (SI.light*Λ) ⁻¹' W) bad (SI.light*13) M
      (SI.light*Λ) := readout pr n (M:=M) {t with size := size} j cp h
    (test E U n bad t.measurable t.finite size t.separated.symm)
  refine ⟨⟨E,U,k,n,j,h,?_⟩,exactCuts,rd⟩
  intro ε Z s valid plant safe
  have u := subset_closure.trans n.wall
  refine read.project u (fun z => (s z).state) ?_ safe
  intro z
  have q := valid z
  have ct : Continuous (Dilation.back (SI.light*Λ)) := by unfold Dilation.back; fun_prop
  have lr : SI.light*13 ≤ SI.light*13+2 := by linarith
  exact ⟨q.gauss,x.reference ha,y.reference ha,SI.System.spatial q.locality q.uniform
    q.reactions ha n.cuts.reg_A.op.measurableSet n.cuts.reg_O.op.measurableSet
    (w.preimage ct).measurableSet u n.cuts.reg_E.bd.measure_lt_top.ne
    ⟨t.measurable,(cthickening_mono lr _).trans t.inner,(cthickening_mono lr _).trans t.outer⟩ mc⟩

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
