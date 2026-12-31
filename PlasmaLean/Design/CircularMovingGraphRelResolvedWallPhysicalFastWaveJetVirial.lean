/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetMeasured
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlanePositive

/-! # The loaded device has a nonzero current at launch -/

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

section
variable (d : Loaded b W S w Λ)
include d

theorem row_smooth (e : Space) :
    ContDiff ℝ 1 (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) := by
  have g : stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e =
      fun z => J.pressure (w/Λ) (Λ⁻¹ • z) • e + S (w/Λ) (Λ⁻¹ • z) e :=
    funext fun z => (physical_moments d.profile.data d.width d.length d.stress z).2.2.2 e
  rw [g]
  have a : ContDiff ℝ 1 (fun z : Space => Λ⁻¹ • z) := by fun_prop
  exact (((pressure_smooth J (div_pos d.width d.length)).of_le (by simp)).comp a
    |>.smul contDiff_const).add (((d.stress.smooth e).of_le (by simp)).comp a)

theorem row_off (e y : Space) (h : y ∉ gas v w Λ) :
    stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e y = 0 := by
  have g (p : Species.Momentum) :
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (y,p) = 0 :=
    Classical.byContradiction fun g => h (d.initial.support _ g).1
  simp only [stressRow, particleRow,g,zero_mul,zero_smul,integral_zero]

theorem row_compact (e : Space) :
    HasCompactSupport (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) := by
  apply hasCompactSupport_of_vanish (d.initial.compact.image continuous_fst)
  intro y h
  have g (p : Species.Momentum) :
      launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (y,p) = 0 :=
    Classical.byContradiction fun g => h ⟨(y,p),subset_closure g,rfl⟩
  simp only [stressRow, particleRow,g,zero_mul,zero_smul,integral_zero]

theorem gas_inhabited : (gas v w Λ).Nonempty := by
  let z := Forms.torusMap v.pair.R v.pair.z 0
  have a : z ∈ outsideRegion v := v.v.dom.nested (v.pair.first ⟨0,rfl⟩)
  exact ⟨Λ • z,mem_thickening_iff.mpr
    ⟨Λ • z,(expand_mem d.length).mpr a,by rw [dist_self]; exact d.width⟩⟩

theorem row_divergence (h : ∀ z, (J.state w Λ (S (w/Λ))).current z = 0)
    (e z : Space) :
    fieldDiv (stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e) z = 0 := by
  by_cases j : z ∈ closure (gas v w Λ)
  · have m : z ∈ expand Λ (closure v.W) := subset_closure (d.initial.contained j)
    let Y := LaunchStress.magnetic v w Λ
    obtain ⟨a,c,g⟩ := d.initial.total_field z m
    have k : fieldCurl Y z = 0 :=
      g.trans ((J.physical_source (S (w/Λ)) d.width d.length z).symm.trans (h z))
    have u : fieldDiv (fun y => row 0 (Y y) e) z = 0 := by
      rw [row_div (differentiableAt_const _) (a.differentiableAt one_ne_zero) c,k]
      have q (B : Space) : Fields.cross 0 B = 0 := by ext i; fin_cases i <;> simp [Fields.cross,crossProduct]
      simp [q]

    have b := d.initial.balanced z m e
    let T := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S) e
    let U := fun y => row 0 (Y y) e
    have o : DifferentiableAt ℝ T z := (row_smooth (d:=d) e).differentiable one_ne_zero z
    have v : DifferentiableAt ℝ U z :=
      (row_diff contDiffAt_const a e).differentiableAt one_ne_zero
    change fieldDiv (T + U) z = 0 at b
    have i (L M : Space →L[ℝ] Space) : divOp (L+M) = divOp L+divOp M := by
      simp [divOp,Finset.sum_add_distrib]
    change fieldDiv U z = 0 at u
    rw [fieldDiv,fderiv_add o v,i,← fieldDiv,← fieldDiv,u,add_zero] at b
    exact b
  exact fieldDiv_vanish isClosed_closure
    (fun y m => row_off (d:=d) e y (fun n => m (subset_closure n))) z j
end

/-- The thermally occupied gas has strictly positive integrated trace.
This rules out an identically zero source for the magnetic field. -/
theorem exists_current (d : Loaded b W S w Λ) :
    ∃ z, (J.state w Λ (S (w/Λ))).current z ≠ 0 := by
  by_contra! h
  let Y := stressRow (x:=x) (ε:=ε) (J:=J) (w:=w) (Λ:=Λ) (S:=S)
  let G := fun i y => ⟪Y (frame i) y,frame i⟫
  let T := fun y => ∑ i, G i y
  have c (i) : Continuous (G i) :=
    (row_smooth (d:=d) (frame i)).continuous.inner continuous_const
  have a (i) : Integrable (G i) :=
    (c i).integrable_of_hasCompactSupport
      ((row_compact (d:=d) (frame i)).comp_left (g:=fun u => ⟪u,frame i⟫) (by simp))
  have t : Continuous T := continuous_finsetSum _ (fun i _ => c i)
  have j : Integrable T := integrable_finsetSum _ (fun i _ => a i)
  have p : 0 ≤ T := by
    intro y
    by_cases k : y ∈ gas v w Λ
    · exact ((d.initial.positive y).mp k).le
    exact le_of_eq (trace_in_gas d.profile.data k).symm
  obtain ⟨z,g⟩ := gas_inhabited (d:=d)
  have v : T z ≠ 0 := ((d.initial.positive z).mp g).ne'
  have q := integral_pos_of_integrable_nonneg_ne_zero t j p v
  have w (i) : ∫ y, G i y = 0 := mean_zero (frame i)
    (row_smooth (d:=d) _) (row_compact (d:=d) _) (row_divergence (d:=d) h _)
  unfold T at q
  rw [integral_finsetSum _ (fun i _ => a i)] at q
  simp [w] at q

theorem initial_scale (d : Loaded b W S w Λ) (y : Space) :
    (J.state w Λ (S (w/Λ))).scale y ∈ Ioc (0:ℝ) 1 :=
  cold_range (Mollifier.range d.width (expand Λ (outsideRegion v)) y)

theorem initial_symm (d : Loaded b W S w Λ) (y e t : Space) :
    ⟪(J.state w Λ (S (w/Λ))).stress y e,t⟫ = ⟪e,(J.state w Λ (S (w/Λ))).stress y t⟫ :=
  d.stress.symmetric (Λ⁻¹ • y) e t

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
