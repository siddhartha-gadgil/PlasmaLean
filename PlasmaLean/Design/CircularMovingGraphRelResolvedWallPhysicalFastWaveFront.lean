/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveAverage

/-! # Causal support of the odd Maxwell channel -/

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


open MaxwellGroup.Kirchhoff WaveZone Discrepancy.Exterior

variable {U V A B : MaxwellGroup.State} {D : Set Space} {f : Space → Space}

/-- At time t every source point is strictly inside the backward sphere
from every detector point. Both distances and times are in c=1 units. -/
def Passed (j : Space → Space) (D : Set Space) (t : ℝ) : Prop :=
  ∀ x ∈ D, ∀ z, j z ≠ 0 → dist z x < t

variable {j : Space → Space}
open MaxwellGroup.Kernel

theorem Passed.mono (a : Passed j D t) (q : t ≤ s) : Passed j D s :=
  fun x i z r => (a x i z r).trans_le q

theorem Passed.outside (a : Passed j D t) {y z : Space} (m : ‖y‖ = t)
    (r : j z ≠ 0) : z - y ∉ D := by
  intro h
  have k := a _ h _ r
  rw [dist_eq_norm,sub_sub_cancel,m] at k
  exact lt_irrefl _ k

theorem Passed.separate (a : Passed j D t)
    (b : ∀ᵐ x, V x = injection (j x)) (n : ∀ᵐ x, x ∉ D → A x = 0)
    {y : Space} (m : ‖y‖ = t) : inner ℂ V (moved y A) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [b,moved_ae y A,
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae n] with z k g h
  rw [Pi.zero_apply]
  by_cases r : j z = 0
  · rw [k,r,map_zero,inner_zero_left]
  rw [g,h (a.outside m r),inner_zero_right]

theorem length_ray (p : 0 ≤ t) (θ : Kirchhoff.Ray) : ‖t • (θ:Space)‖ = t := by
  rw [norm_smul,mem_sphere_zero_iff_norm.mp θ.property,mul_one,
    Real.norm_eq_abs,abs_of_nonneg p]

/-- Vanishing of the electric pairing follows directly from the strong
Huygens formula and skew-adjointness of the translated generator. -/
theorem Passed.electric_pair (a : Passed j D t) (p : 0 ≤ t)
    (h : Graph U V) (m : Kirchhoff.reverse U = -U)
    (b : ∀ᵐ x, V x = injection (j x))
    (c : Graph A B) (l : Kirchhoff.reverse A = A)
    (n : ∀ᵐ x, x ∉ D → A x = 0) : inner ℂ (MaxwellGroup.free t U) A = 0 := by
  rw [free_electric m l c]
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards with θ
  have i := h.skew_pair (translate_graph c (t • (θ:Space)))
  rw [a.separate b n (length_ray p θ),zero_add] at i
  exact i

/-- For the magnetic pairing the directly supported quantity is its
time derivative. -/
theorem Passed.magnetic_deriv (a : Passed j D t) (p : 0 ≤ t)
    (h : Graph U V) (b : ∀ᵐ x, V x = injection (j x))
    (c : Graph A B) (l : Kirchhoff.reverse A = -A)
    (n : ∀ᵐ x, x ∉ D → B x = 0) :
    HasDerivAt (fun s => inner ℂ (MaxwellGroup.free s U) A) 0 t := by
  have iv : Kirchhoff.reverse V = V := by
    apply Lp.ext
    filter_upwards [b,reverse_ae V] with x i y
    rw [y,i]
    ext k
    fin_cases k <;> simp [Kirchhoff.parity,injection]
  have z : (∫ θ : Kirchhoff.Ray, inner ℂ V (moved (t • (θ:Space)) B) ∂sphereLaw) = 0 :=
    integral_eq_zero_of_ae (ae_of_all _ fun θ => a.separate b n (length_ray p θ))
  have r := reverse_pair (MaxwellGroup.free t V) A
  rw [reverse_free,iv,l,inner_neg_right] at r
  have g := dual_odd V c t
  rw [inner_sub_left,r,z,mul_zero,mul_zero] at g
  have e : inner ℂ (MaxwellGroup.free t V) A = 0 := by linear_combination g/2
  have y := (h.derivative t).inner ℂ (hasDerivAt_const t A)
  rw [inner_zero_right,zero_add,e] at y
  exact y

theorem Passed.magnetic_pair (a : Passed j D t) (p : 0 ≤ t)
    (h : Graph U V) (m : Kirchhoff.reverse U = -U)
    (e : ∀ φ ψ : ScalarTest, HasCompactSupport (⇑ψ) →
      MaxwellGroup.divergence U φ ψ = 0)
    (b : ∀ᵐ x, V x = injection (j x))
    (c : Graph A B) (l : Kirchhoff.reverse A = -A)
    (n : ∀ᵐ x, x ∉ D → B x = 0)
    (v : ∀ᵐ x, A x = MaxwellGroup.magnetic (f x))
    (q : ContDiff ℝ ∞ f) (k : HasCompactSupport f) :
    inner ℂ (MaxwellGroup.free t U) A = 0 := by
  apply no_plateau e m v q k
  intro r tr
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=t) (b:=r) (f:=fun s => inner ℂ (MaxwellGroup.free s U) A) (f':=fun _ => 0)
    (fun s hs => by
      have u := (uIcc_of_le tr ▸ hs : s ∈ Icc t r).1
      exact (a.mono u).magnetic_deriv (p.trans u) h b c l n) intervalIntegrable_const
  rw [intervalIntegral.integral_const,smul_zero] at z
  exact sub_eq_zero.mp z.symm

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
