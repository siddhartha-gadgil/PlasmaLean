/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPolynomial

/-! # Virial obstruction to vanishing launch current -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress
variable (d : BalancedPulse b W S w Λ L F hi rate)


/-- Compact solenoidal rows have zero mean in every direction. -/
theorem mean_zero {Y : Space → Space} (e : Space)
    (s : ContDiff ℝ 1 Y) (k : HasCompactSupport Y) (h : ∀ z, fieldDiv Y z = 0) :
    (∫ z, ⟪Y z,e⟫) = 0 := by
  let L := InnerProductSpace.toDual ℝ Space e
  have g : (fun z => ⟪Y z,e⟫) = fieldDiv (fun z => L z • Y z) := by
    funext z
    rw [fieldDiv_smul (L.differentiableAt) (s.differentiable one_ne_zero _),h,mul_zero,
      add_zero,QSRank.along,L.fderiv]
    exact real_inner_comm e _
  rw [g]
  exact integral_fieldDiv_eq_zero (L.contDiff.smul s) (k.smul_left (f:=⇑L))

def stressRow (e y : Space) := particleRow (fun p =>
  launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (y,p)) e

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

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
