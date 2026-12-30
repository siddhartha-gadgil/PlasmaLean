/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPricePolarGauge

/-! # An algebraic detector depending only on the two magnetic traces -/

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


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

def probe (X Y : Space) : Space :=
  ‖Y-X‖^2 • Y - ⟪Y-X,Y⟫ • (Y-X)

def Active (X Y : Plane → Space) : Prop :=
  ∀ e : Space, ‖e‖ = 1 → ∃ q, ⟪e,probe (X q) (Y q)⟫ ≠ 0

theorem probe_orthogonal (X Y : Space) :
    ⟪Y-X,probe X Y⟫ = 0 := by
  rw [probe,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

theorem probe_nonzero {X Y : Space} (u : X ≠ 0) (h : ∀ a : ℝ, Y ≠ a • X) :
    ⟪Y,probe X Y⟫ ≠ 0 := by
  have i : Y-X ≠ 0 := sub_ne_zero.mpr (by simpa using h 1)
  have p : 0 < ‖Y-X‖^2 := sq_pos_of_pos (norm_pos_iff.mpr i)
  intro k
  have z : probe X Y = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    nth_rw 1 [probe]
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,k,probe_orthogonal]
    ring
  have l : (‖Y-X‖^2-⟪Y-X,Y⟫) • Y = (-⟪Y-X,Y⟫) • X := by
    rw [probe,smul_sub,sub_eq_zero] at z
    rw [sub_smul,neg_smul,z]
    abel
  have t : ‖Y-X‖^2-⟪Y-X,Y⟫ ≠ 0 := by
    intro e
    rw [e,zero_smul,eq_comm,smul_eq_zero] at l
    have v := neg_eq_zero.mp (l.resolve_right u)
    linarith
  apply h ((‖Y-X‖^2-⟪Y-X,Y⟫)⁻¹*(-⟪Y-X,Y⟫))
  rw [mul_smul,← l,inv_smul_smul₀ t]

theorem probe_lift {X Y : Space} {q : Plane} {u v : Plane}
    (i : fderiv ℝ K q u = X) (j : fderiv ℝ K q v = Y) :
    ∃ w, fderiv ℝ K q w = probe X Y :=
  ⟨‖Y-X‖^2 • v - ⟪Y-X,Y⟫ • (v-u),by simp only [map_sub,map_smul,i,j,probe]⟩

/-- The detector is the projection along the physical sheet current
multiplied by that current's squared norm. -/
theorem probe_normal {X Y n : Space} (u : ‖n‖ = 1) (x : ⟪X,n⟫ = 0)
    (y : ⟪Y,n⟫ = 0) : probe X Y =
      ⟪Y,Fields.cross n (Y-X)⟫ • Fields.cross n (Y-X) := by
  have a := real_inner_self_eq_norm_sq n
  rw [u,one_pow] at a
  have b : ⟪Y-X,n⟫ = 0 := by rw [inner_sub_left,x,y,sub_zero]
  have triple (i j k : Space) : Fields.cross i (Fields.cross j k) = ⟪k,i⟫ • j - ⟪j,i⟫ • k := by
    ext l
    fin_cases l <;> simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct] <;> ring
  rw [probe,← real_inner_self_eq_norm_sq]
  generalize Y-X = d at b ⊢
  have v : Fields.cross n (Fields.cross d Y) = 0 := by
    rw [triple,y,b,zero_smul,zero_smul,sub_zero]
  have z := triple n n (Fields.cross d Y)
  have r : ⟪Fields.cross d Y,n⟫ = ⟪Y,Fields.cross n d⟫ := by
    simp [PiLp.inner_apply,Fin.sum_univ_three,Fields.cross,crossProduct]
    ring
  rw [v,a,r,one_smul,show Fields.cross n 0 = 0 by
    ext i
    fin_cases i <;> simp [Fields.cross,crossProduct],eq_comm,sub_eq_zero] at z
  have w : Fields.cross d (⟪Y,Fields.cross n d⟫ • n) =
      - (⟪Y,Fields.cross n d⟫ • Fields.cross n d) := by
    generalize ⟪Y,Fields.cross n d⟫ = r
    ext i
    fin_cases i <;> simp [Fields.cross,crossProduct] <;> ring
  rw [z,triple,real_inner_comm d Y] at w
  rw [← neg_inj,neg_sub,← w]

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
