/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgePhysical

/-! # How the represented scalar selects good points for a local test -/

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

variable {κ : ℝ} {X : Space} {J : ℝ → Space → Space}
    (pκ : 0 < κ) (flux : ∀ t z Y, ⟪Y,J t z⟫ = κ * r.stressSI t X Y z)

variable {a₀ a₁ : ℝ} {D U : Set Space}
    (op : IsOpen W) (mh : Measurable H) (he : 0 < ε) (sg : ∀ D, Sample.Singular D rate)
    (ha : a₀ ∈ Icc (0:ℝ) 10) (hb : a₁ ∈ Icc (0:ℝ) 10) (lt : a₀ < a₁)

include pκ flux ha hb in
/-- At points within the scalar threshold of launch, a good interior
flux or a small exterior row follows from the same phase density. -/
theorem good_points {M δ p k : ℝ} {g : Space → ℝ} {ρ S : ℝ → Space → ℝ}
    (b : Balance (Dilation.back (SI.light*Λ) ⁻¹' W) 10 M ρ S J)
    (s : tsupport g ⊆ Dilation.back (SI.light*Λ) ⁻¹' W)
    (a : ∀ᵐ z ∂volume, (z ∈ D → 2*p ≤ scalarSI r 0 z) ∧ (z ∉ D → scalarSI r 0 z = 0))
    (d : ∀ t z, p ≤ scalarSI r t z → δ ≤ ⟪X,J t z⟫)
    (f : ∀ z ∈ D, ∀ V : Space, ‖V‖ ≤ M → δ ≤ ⟪X,V⟫ →
      g z*k ≤ fderiv ℝ g z V)
    (op : IsOpen W) (t : ℝ) (ht : t ∈ Icc a₀ a₁)
    (η : ℝ) (y : 0 < η) (w : η ≤ p) :
    ∀ᵐ z ∂volume, z ∈ tsupport g → |scalarSI r t z - scalarSI r 0 z| ≤ η →
      (z ∈ D → g z*k ≤ fderiv ℝ g z (J t z)) ∧
      (z ∉ D → ‖J t z‖ ≤ (3*κ*‖X‖)*η) := by
  have o := op.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop)
  have h : t ∈ Icc (0:ℝ) 10 := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  filter_upwards [a,(ae_restrict_iff' o.measurableSet).mp (b.flux t h)] with z u v l m
  constructor
  · intro i
    exact f z i _ (v (s l)) (d t z (by linarith only [w,u.1 i,(abs_le.mp m).1]))
  intro i
  apply exterior_row r pκ flux t z y.le
  linarith only [u.2 i,(abs_le.mp m).2]

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
