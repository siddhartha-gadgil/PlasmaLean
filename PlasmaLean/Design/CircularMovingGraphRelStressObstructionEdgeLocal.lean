/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeGood

/-! # Pressure variation in every neighborhood of any outer edge point -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}

open MaxwellGroup Column MeteredRun

variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

variable {a₀ a₁ : ℝ} {D U : Set Space}
    (op : IsOpen W) (mh : Measurable H) (he : 0 < ε) (sg : ∀ D, Sample.Singular D rate)
    (ha : a₀ ∈ Icc (0:ℝ) 10) (hb : a₁ ∈ Icc (0:ℝ) 10) (lt : a₀ < a₁)

include op mh he sg ha hb lt in
/-- Local force of the edge argument. For every pulse segment and every
neighborhood of any boundary point, the construction produces a detector
there and thresholds for error, volume and time. No exposed-point
hypothesis, smooth interface chart or time regularity of cells is used. -/
theorem local_change {p : ℝ} (pp : 0 < p) (d : IsCompact D)
    (reg : D ⊆ closure (interior D))
    (s : D ⊆ Dilation.back (SI.light*Λ) ⁻¹' W)
    (a : ∀ᵐ z ∂volume, (z ∈ D → 2*p ≤ scalarSI r 0 z) ∧ (z ∉ D → scalarSI r 0 z = 0))
    {x₀ : Space} (b : x₀ ∈ frontier D) (o : IsOpen U) (u : x₀ ∈ U) :
    ∃ (g : Space → ℝ) (C R E : ℝ), ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      tsupport g ⊆ U ∩ (Dilation.back (SI.light*Λ) ⁻¹' W) ∧ 0 ≤ C ∧ 0 ≤ R ∧ 0 ≤ E ∧
      0 < (∫ x in D, g x) ∧
      let G := ∫ x in D, g x
      let H := ∫ x, ‖fderiv ℝ g x‖
      let η := min p (G/(1+H*E))
      ∃ u v, a₀ ≤ u ∧ u < v ∧ v ≤ a₁ ∧ v-u = min ((a₁-a₀)/2) (G/(2*(C+1))) ∧
        ∀ t ∈ Ioo u v, ENNReal.ofReal (G/(R+1)) ≤
          volume {z | z ∈ tsupport g ∧ η < |scalarSI r t z - scalarSI r 0 z|} := by
  have ow := op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)
  obtain ⟨z,⟨j,w⟩,X,hx,e⟩ := contact d o b u
  obtain ⟨M,ρ,S,J,κ,B,pk,flux⟩ := momentum_balance r op mh he sg X
  obtain ⟨δ,qd,f⟩ := interior_row r pk flux hx pp
  let ℓ := 2 * (2+(a₁-a₀)) * M/(a₁-a₀) + 3
  have m := B.pos
  have l := sub_pos.mpr lt
  have pl : 0 < ℓ := by unfold ℓ; positivity
  let k := ℓ/(δ/2)
  have q : 0 < k := div_pos pl (half_pos qd)
  obtain ⟨g,c,h,t,n,pg,mg,f'⟩ := edge_probe d (reg j) e
    (o.inter ow) ⟨w,s j⟩ m qd q
  rw [show k * (δ/2) = ℓ from div_mul_cancel₀ _ (half_pos qd).ne'] at f'
  have bs := t.trans inter_subset_right
  obtain ⟨T,pt,rt⟩ := physical_rate r flux op mh he sg c h bs
  obtain ⟨R',pr,br⟩ := loss_bound c h ℓ M
  have rate := fun v (hv : v ∈ Icc a₀ a₁) w (hw : w ∈ Icc a₀ a₁) =>
    rt v ⟨ha.1.trans hv.1,hv.2.trans hb.2⟩ w ⟨ha.1.trans hw.1,hw.2.trans hb.2⟩
  have pe : 0 ≤ 3 * κ * ‖X‖ := by positivity
  refine ⟨g,T,R',_,c,h,t,pt,pr,pe,pg,?_⟩
  exact local_threshold ow d B ha hb lt c h bs n pg mg (l:=ℓ) rfl pt rate pr br pe pp
    (err:=fun t z => |scalarSI r t z - scalarSI r 0 z|) (error_meas r op mh he sg)
    (good_points r pk flux ha hb B bs a f f' op)

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
