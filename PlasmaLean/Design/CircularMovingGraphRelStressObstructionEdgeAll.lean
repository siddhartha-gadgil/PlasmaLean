/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeCompact

/-! # The entire outer edge is active at a common dense set of times -/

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

variable {t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Icc (0:ℝ) 10) (ht₁ : t₁ ∈ Icc (0:ℝ) 10) (lt : t₀ < t₁)
    (mh : Measurable H) (he : 0 < ε) (pl : 0 < Λ) (sg : ∀ D, Sample.Singular D rate)

include wall mh he pl sg in
/-- A common dense Gδ of times detects the entire outer boundary.
At each fixed positive resolution both volume and amplitude are locally
uniform over all boundary points. This is a category conclusion only.
It gives no full-measure assertion for this common set of times. -/
theorem entire_edge :
    ∃ T : Set ℝ, IsGδ T ∧ Dense T ∧ ∀ t ∈ T, t ∈ Icc (0:ℝ) 10 →
      ∀ h : ℝ, 0 < h → ∃ η m : ℝ, 0 < η ∧ 0 < m ∧ ∀ᶠ w in 𝓝 t,
      ∀ x₀ ∈ frontier (Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)),
        ENNReal.ofReal m ≤ volume {z | z ∈ ball x₀ h ∧ Dilation.back (SI.light*Λ) z ∈ W ∧
          z ∈ collar v (SI.light*Λ) (SI.light*13) ∧
          η < |scalarSI r w z - scalarSI r 0 z|} := by
  let D := Dilation.back (SI.light*Λ) ⁻¹' closure (core v.S v.w)
  let A (w η : ℝ) := {z | Dilation.back (SI.light*Λ) z ∈ W ∧
    z ∈ collar v (SI.light*Λ) (SI.light*13) ∧ η < |scalarSI r w z - scalarSI r 0 z|}
  have ant (w) : Antitone (A w) :=
    fun _ _ ab _ h => ⟨h.1,h.2.1,ab.trans_lt h.2.2⟩
  let Q (O : Set Space) (t : ℝ) := ∃ η m : ℝ, 0 < η ∧ 0 < m ∧
    ∀ᶠ w in 𝓝 t, ENNReal.ofReal m ≤ volume (O ∩ A w η)
  have mono : ∀ O O', O ⊆ O' → ∀ t, Q O t → Q O' t := by
    rintro O O' s t ⟨η,m,p,q,e⟩
    exact ⟨η,m,p,q,e.mono fun _ h =>
      h.trans (measure_mono (inter_subset_inter_left _ s))⟩
  have local_obs : ∀ O, IsOpen O → (O ∩ frontier D).Nonempty →
      ∀ a b : ℝ, 0 ≤ a → b ≤ 10 → a < b →
      ∃ u v, a ≤ u ∧ u < v ∧ v ≤ b ∧ ∀ t ∈ Ioo u v, Q O t := by
    rintro O o ⟨z,u,h⟩ a b ha hb j
    obtain ⟨p,q,η,m,k,l,w,d,e,y⟩ := edge_change r wall
      ⟨ha,j.le.trans hb⟩ ⟨ha.trans j.le,hb⟩ j mh he pl sg h o u
    refine ⟨p,q,k,l,w,?_⟩
    intro t ht
    refine ⟨η,m,d,e,?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact y s hs
  obtain ⟨T,b,d,f⟩ := all_patches mono local_obs
  have cp : IsCompact D := (occupied wall (mul_pos light_pos pl)).1
  have cf := cp.of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans cp.isClosed.closure_subset)
  exact ⟨T,b,d,fun t ht i h ph => compact_edge ant cf ph (f t ht i)⟩

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
