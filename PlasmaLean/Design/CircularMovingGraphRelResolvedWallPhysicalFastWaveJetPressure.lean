/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetVirial

/-! # Pressure divergence and solenoidal launch current on the occupied gas -/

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

namespace Wave
open Onset
variable {K t : ℝ} {Z : Species.Phase → ℝ}


open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior
open Average
namespace Release
variable {a : Fin 6 → ℝ} {K₀ C : ℝ} {H : Species.Phase → ℝ}

open LaunchStress Mollifier.Residual

variable (d : Loaded b W S w Λ)

include d in
theorem pressure_equation {z : Space} (h : 0 < fraction w (expand Λ (outsideRegion v)) z)
    (e : Space) :
    let Y := J.state w Λ (S (w/Λ))
    let B := LaunchStress.magnetic v w Λ
    fieldDiv (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) z =
      ⟪Fields.cross (Y.current z) (B z),e⟫ := by
  intro Y B
  have j : z ∈ gas v w Λ := (open_fraction (region_open v Λ) d.width z).mpr h
  have m : z ∈ expand Λ (closure v.W) := subset_closure (d.initial.contained (subset_closure j))
  obtain ⟨a,c,g⟩ := d.initial.total_field z m
  have k : fieldCurl B z = Y.current z :=
    g.trans (J.physical_source (S (w/Λ)) d.width d.length z).symm
  have u : fieldDiv (fun y => row 0 (B y) e) z = -⟪Fields.cross (Y.current z) (B z),e⟫ := by
    rw [row_div (differentiableAt_const _) (a.differentiableAt one_ne_zero) c,k]
    simp [B]
  have b := d.initial.balanced z m e
  let T := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
  let U := fun y => row 0 (B y) e
  have o : DifferentiableAt ℝ T z := (row_smooth (d:=d) e).differentiable one_ne_zero z
  have v : DifferentiableAt ℝ U z :=
    (row_diff contDiffAt_const a e).differentiableAt one_ne_zero
  change fieldDiv (T + U) z = 0 at b
  have i (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
    simp [divOp,Finset.sum_add_distrib]
  change fieldDiv U z = _ at u
  rw [fieldDiv,fderiv_add o v,i,← fieldDiv,← fieldDiv,u,← sub_eq_add_neg] at b
  exact sub_eq_zero.mp b

include d in
theorem solenoidal_flow (k : ℝ) :
    let j := fun z => k • (J.state w Λ (S (w/Λ))).current z
    ContDiff ℝ 1 j ∧ HasCompactSupport j ∧ (∀ z, fieldDiv j z = 0) ∧
      ∀ z, fraction w (expand Λ (outsideRegion v)) z = 0 → j z = 0 := by
  intro j
  have a : ContDiff ℝ 2 (Traces.physical v w Λ) := d.initial.field.of_le (by simp)
  have e : (J.state w Λ (S (w/Λ))).current = fieldCurl (Traces.physical v w Λ) :=
    funext (J.physical_source _ d.width d.length)
  have s : ContDiff ℝ 1 (fieldCurl (Traces.physical v w Λ)) := by
    have eq : fieldCurl (Traces.physical v w Λ) = curlCLM ∘ fderiv ℝ (Traces.physical v w Λ) := by
      funext z
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    rw [eq]
    exact curlCLM.contDiff.comp (a.fderiv_right (by norm_num))
  have zero (z : Space) (h : ∀ p, launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,p) = 0) :
      j z = 0 := by
    unfold j
    rw [e,← d.initial.current]
    simp only [particleCurrent,h,zero_smul,integral_zero,smul_zero]
  refine ⟨(contDiff_const (c:=k)).smul (e.symm ▸ s),?_,?_,?_⟩
  · apply hasCompactSupport_of_vanish (d.initial.compact.image continuous_fst)
    intro z h
    exact zero z fun p => by_contra fun g => h ⟨(z,p),subset_closure g,rfl⟩
  · intro z
    rw [Velocity.div_scale,e,curl_solenoidal a,mul_zero]
  intro z h
  have m : z ∉ gas v w Λ :=
    fun q => ((open_fraction (region_open v Λ) d.width z).mp q).ne' h
  exact zero z fun p => by_contra fun u => m (d.initial.support _ u).1

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
