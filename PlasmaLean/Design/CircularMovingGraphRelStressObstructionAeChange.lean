/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeCone

/-! # A fixed scalar departure in every patch with normal in the cone -/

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

/-- One detector direction works on a neighborhood of physical unit
normals for this run. A single amplitude works for every spatial scale. -/
theorem cone_change (op : IsOpen W) (mh : Measurable H) (he : 0 < ε)
    (sg : ∀ D, Sample.Singular D rate)
    {O : Set Space} (o : IsCompact O) (s : O ⊆ Dilation.back (SI.light*Λ) ⁻¹' W)
    {p : ℝ} (pp : 0 < p)
    (launch : ∀ᵐ z ∂volume, (z ∈ O → 2*p ≤ scalarSI r 0 z) ∧ (z ∉ O → scalarSI r 0 z = 0))
    {X : Space} (hx : X ≠ 0) :
    ∃ (N : Set Space) (η : ℝ), IsOpen N ∧ X ∈ N ∧ 0 < η ∧
      ∀ Y ∈ N, ∀ z ∈ O,
      (∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ O ↔ ⟪Y,y⟫ ≤ 0) →
      ∀ A : Set Space, IsOpen A → z ∈ A →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10),
        0 < volume {x | x ∈ A ∧ Dilation.back (SI.light*Λ) x ∈ W ∧
          x ∈ collar v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r t x - scalarSI r 0 x|} := by
  have ow := op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)
  obtain ⟨M,ρ,S,J,κ,b,pk,flux⟩ := momentum_balance r op mh he sg X
  obtain ⟨δ,pδ,f⟩ := interior_row r pk flux hx pp
  obtain ⟨N,η,k,l,j,a,h⟩ := cone_test ow b hx pδ
    (show 0 ≤ 3*κ*‖X‖ by positivity) pp
  refine ⟨N,η,k,l,j,?_⟩
  intro Y hy z u tan A oa za
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    h Y hy O o z (s u) tan _ (oa.inter ow) ⟨za,s u⟩] with t ht n
  by_contra! e
  apply n
  have q : ∀ᵐ x ∂volume, ¬(x ∈ A ∧ Dilation.back (SI.light*Λ) x ∈ W ∧
      x ∈ collar v (SI.light*Λ) (SI.light*13) ∧
      η < |scalarSI r t x - scalarSI r 0 x|) := by
    rw [ae_iff]
    simpa only [not_not] using nonpos_iff_eq_zero.mp e
  filter_upwards [launch,q,off_collar r ht] with x m w v y
  have u : |scalarSI r t x - scalarSI r 0 x| ≤ η := by
    by_contra! d
    apply w
    refine ⟨y.1,y.2,?_,d⟩
    by_contra l
    rw [v l,sub_self,abs_zero] at d
    exact j.not_ge d.le
  constructor
  · intro i
    exact f t x (by linarith only [a,m.1 i,(abs_le.mp u).1])
  intro i
  apply exterior_row r pk flux t x j.le
  linarith only [m.2 i,(abs_le.mp u).2]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
