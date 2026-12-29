/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedJoint
public import PlasmaLean.Design.CircularMovingGraphRelResolvedCurrent
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRun
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRun

/-! # Comparison across the smoothed interfaces without planar dynamics -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open Pulse.Discrepancy.Exterior Pulse.Exterior Column
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      s (f₀ n) (k n) h (δ n))

variable {A' J r₀ : ℝ} {b : ℕ → Space} {center : Space} {Y : Pulse.Exterior.Profile}
    {V' : ℝ → Cell}

/-- No distance from the two interfaces is assumed. The comparison
uses a single isotropic gas on the whole backward cone. -/
theorem Run.radial_cone (u : Mollifier.Traces v)
    (large : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (ref : ReferenceCell v.a s P A' L Y V') (pa : 0 ≤ A') (le : A' ≤ T)
    (hit : ∀ᶠ n in atTop, A' ≤ (r n).time) (size : r₀+A' < J) (pd : 0 ≤ r₀)
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (initial : Tendsto (fun n => phaseDistance (b n) center J (f₀ n) Y 0) atTop (𝓝 0)) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      Near (b n) center r₀ A' pa Y (k n) (field v (pw n) (pΛ n)) (prefixHistory le (r n).u) (r n).f (Z n) := by
  obtain ⟨D,C,hD,hC,cost⟩ := residual_cost (Lift.physical L s v.a.p P) (P.loss+shift P)
    (charges e) ref.smooth ref.compact
  obtain ⟨Z,z,locality⟩ := departure_uniform (pw:=pw) (pl:=pΛ) u large thin lim
    (show 0 ≤ J by linarith)
  refine ⟨_,Departure.ceilingRhs_limit (charges e) A' (P.A+A'*N) C J D L lim initial z,?_⟩
  filter_upwards [hit,locality,lim.eventually (gt_mem_nhds (show (0:ℝ) < J-(r₀+A') by linarith))]
    with n hn j g
  have cap (t : ℝ) (ht : t ∈ Icc 0 A') : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → (r n).f t z = 0 :=
    ((r n).support t (Icc_subset_Icc_right hn ht)).mono fun _ o y =>
      o (fun w => y.not_ge (mem_closedBall_zero_iff.mp w))
  have budget (t : ℝ) (ht : t ∈ Icc 0 A') : P.A+t*N ≤ P.A+A'*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (r n).source.safe.growth) _
  have m := Departure.near ((r n).full.prefix pa le) (small n) ref.smooth ref.compact ref.radial
    cost hD hC ref.agrees ref.ode cap ref.mem ref.cap
    (field_ae v (pw n) (pΛ n)) (b n) center (j _)
    (unit n) (pos n).le le_rfl (by linarith) budget (pos n)
    (show r₀ ≤ J-ε n-A' by linarith)
  rw [(r n).full.initial] at m
  exact m

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
