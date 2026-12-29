/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularDivergence

/-! # The actual current has nonzero measure support by the global pressure trace -/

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


/-- The thermally occupied gas has strictly positive integrated trace.
This rules out an identically zero source for the magnetic field. -/
theorem exists_current (d : BalancedPulse b W S w Λ L F hi rate) :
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


theorem current_continuous (d : BalancedPulse b W S w Λ L F hi rate) :
    Continuous (J.state w Λ (S (w/Λ))).current := by
  have g : (J.state w Λ (S (w/Λ))).current = fieldCurl (Traces.physical v w Λ) :=
    funext (J.physical_source _ d.width d.length)
  rw [g]
  have c := d.initial.field.continuous_fderiv (by simp)
  let C : (Space →L[ℝ] Space) →ₗ[ℝ] Space :=
    { toFun := curlOp
      map_add' := by
        intro X Y
        ext i
        fin_cases i <;> simp [curlOp] <;> ring
      map_smul' := by
        intro l X
        ext i
        fin_cases i <;> simp [curlOp,mul_sub] }
  exact C.continuous_of_finiteDimensional.comp c

theorem current_occurs (d : BalancedPulse b W S w Λ L F hi rate) :
    ∃ᵐ z ∂volume, (J.state w Λ (S (w/Λ))).current z ≠ 0 := by
  intro h
  obtain ⟨z,j⟩ := exists_current d
  have i : (J.state w Λ (S (w/Λ))).current =ᵐ[volume] 0 :=
    h.mono fun _ g => Classical.byContradiction g
  exact j (congrFun (Measure.eq_of_ae_eq i (current_continuous d) continuous_zero) z)

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
