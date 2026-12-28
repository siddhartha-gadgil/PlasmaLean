/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAePatches

/-! # One pressure tolerance at almost every time and every outer-edge point -/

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

open Axis Forms CoilControl.SmoothBoundary CurvedFace Frequency Stress Vacuum
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} (wall : WallData v H μ p₁ p₂ β i o U V G W Ψ C₁)

variable (mh : Measurable H) (he : 0 < ε) (pl : 0 < Λ) (sg : ∀ D, Sample.Singular D rate)

include wall mh he pl sg in
/-- A single strictly positive amplitude works at almost every time,
at every point of the outer boundary and on every spatial scale. The
volume bound can depend on time and radius, uniformly over centers. -/
theorem ae_edge :
    ∃ η : ℝ, 0 < η ∧ ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ∀ h : ℝ, 0 < h →
      ∃ m : ℝ, 0 < m ∧
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ W ∧
          z ∈ collar v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r t z - scalarSI r 0 z|} := by
  let O := Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)
  have pd := mul_pos light_pos pl
  obtain ⟨d,_,s,f⟩ := occupied wall pd
  let p : ℝ := 461426.870592/2
  have q : 0 < p := by unfold p; norm_num
  have e : ∀ᵐ z ∂volume, (z ∈ O → 2*p ≤ scalarSI r 0 z) ∧ (z ∉ O → scalarSI r 0 z = 0) := by
    filter_upwards [f,initial r] with z hz j
    rw [j,show 2*p = 461426.870592 by unfold p; ring]
    exact hz
  let A (t η : ℝ) := {z | Dilation.back (SI.light*Λ) z ∈ W ∧
    z ∈ collar v (SI.light*Λ) (SI.light*13) ∧ η < |scalarSI r t z - scalarSI r 0 z|}
  have ant (t) : Antitone (A t) :=
    fun _ _ ab _ h => ⟨h.1,h.2.1,ab.trans_lt h.2.2⟩
  let Q (Y : Space) (η : ℝ) := ∀ z ∈ O,
    (∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ O ↔ ⟪Y,y⟫ ≤ 0) →
    ∀ B : Set Space, IsOpen B → z ∈ B →
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), 0 < volume (B ∩ A t η)
  have mono : ∀ X, ∀ a b : ℝ, a ≤ b → Q X b → Q X a := by
    intro X a b ab g z hz tan B o u
    filter_upwards [g z hz tan B o u] with t ht
    exact ht.trans_le (measure_mono (inter_subset_inter_right _ (ant t ab)))
  have y : (sphere (0:Space) 1).Nonempty :=
    ⟨axes 0,mem_sphere_zero_iff_norm.mpr (axes.norm_eq_one 0)⟩
  obtain ⟨η,pe,w⟩ := compact_tolerance (isCompact_sphere _ _) y mono (fun X h =>
    cone_change r wall.wall.op mh he sg d s q e
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp h).trans_ne one_ne_zero)))
  have inc : frontier O ⊆ O := frontier_subset_closure.trans d.isClosed.closure_subset
  have h : ∀ z ∈ frontier O, ∀ B, IsOpen B → z ∈ B →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), 0 < volume (B ∩ A t η) := by
    intro z hz
    obtain ⟨X,j,k⟩ := physical_tangent wall pd hz
    obtain ⟨Y,n,a⟩ := unit_tangent j k
    exact w Y n z (inc hz) a
  refine ⟨η,pe,?_⟩
  filter_upwards [ae_patches (V:=fun t => A t η) h] with t ht r pr
  exact volume_floor (d.of_isClosed_subset isClosed_frontier inc) ht pr

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
