/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastChamber
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastFields

/-! # Rate-independent control up to the regularized stopping time -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

open Pulse.Retarded Pulse.Retarded.Tail

/-- For fixed launch and momentum cutoff the whole regularized family
has a common field bound on the first unit interval. Only the mesh at
which the bound holds depends on the angular rates. -/
theorem opening_fields (d : Loaded b W S w Λ) (q : b.Q ≤ L)
    (hi : Rel.Collision.A + 7000 ≤ F) :
    ∃ C : ℝ, ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) →
      ∀ r : d.Evolution L hi α, ∀ᶠ n in atTop,
        FieldsAt (Species.E (r.k n) (by norm_num : (0:ℝ) ≤ 10) (r.run n).u)
          (Species.B (r.k n) (by norm_num : (0:ℝ) ≤ 10) (r.run n).D (r.run n).u) C 1 ∧
        ∀ t ∈ Icc (0:ℝ) 1, Angular.Truncated L ((r.run n).f t) := by
  obtain ⟨C₀,bd⟩ := v.cap
  obtain ⟨B,_,h⟩ := Pulse.Retarded.field_all Tilt.supplies masses_pos
    (charges (Spatial.chargeUnit ε)) L (stopBudget b.P 10 b.N) C₀ 10
    (b.P.loss+shift b.P) (FixedWave.price C₀ 10 d.width)
  refine ⟨(‖Transport.electric‖+‖Transport.magnetic‖)*B,?_⟩
  intro α ha r
  obtain ⟨δ,pδ,c⟩ := h ha
  have init := fixed_free bd d.width d.length (by norm_num : (0:ℝ) ≤ 10)
  filter_upwards [r.thin.eventually (ge_mem_nhds pδ),
    r.reach 1 (by norm_num)] with n e a
  let j := r.run n
  have z := c rfl r.meas e (j.caps bd q (r.unit n) (r.pos n))
    j.prepared.2.2 (r.unit n) (fun t ht => init _ _ (r.unit n) t (Icc_subset_Icc_right j.le ht))
  have m : Icc (0:ℝ) 1 ⊆ Icc 0 j.time := Icc_subset_Icc_right a
  refine ⟨?_,fun t ht => j.support t (m ht)⟩
  intro t ht
  have g (x : Space) : ‖((r.k n).observe (extend (by norm_num : (0:ℝ) ≤ 10) j.u t) x,
      j.D.val t x)‖ ≤ B := by
    have k₀ := Pulse.Discrepancy.observe_pair (r.k n) j.pos.le (prefixHistory j.le j.u)
      j.D j.pulse.evolution.field.real (bd.background (r.unit n) j.background) t x
    have y : extend j.pos.le (prefixHistory j.le j.u) t =
        extend (by norm_num : (0:ℝ) ≤ 10) j.u t := by
      change prefixHistory j.le j.u (projIcc 0 j.time j.pos.le t) = j.u (projIcc 0 10 _ t)
      rw [projIcc_of_mem j.pos.le (m ht),projIcc_of_mem _ (Icc_subset_Icc_right j.le (m ht))]
      rfl
    have i := k₀.trans (z t (m ht))
    rwa [y] at i
  have i (x : Space) :=
    (add_le_add (Transport.electric.le_opNorm
      ((r.k n).observe (extend (by norm_num : (0:ℝ) ≤ 10) j.u t) x,j.D.val t x))
      (Transport.magnetic.le_opNorm _)).trans
      ((add_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_left (g x) (by positivity)))
  exact ⟨fun x => (le_add_of_nonneg_right (norm_nonneg _)).trans (i x),
    fun x => (le_add_of_nonneg_left (norm_nonneg _)).trans (i x)⟩

end Fast
end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
