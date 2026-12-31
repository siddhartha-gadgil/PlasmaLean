/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastWaveJetTrack

/-! # Spacetime phase trials at an arbitrary fixed physical launch -/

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

open Onset.Exposure
namespace Spectral
open Discrepancy.Comparison
variable {X Y : ℝ → Species.Phase → ℝ} {T γ δ R : ℝ}
  {Z : ℝ → PhaseHilbert} {a : Spectrum}

def moving (_d : Loaded b W S w Λ) (α : Fin 6 → ℝ) :=
  Angular.angular x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (Mixed.clock α)

def speedAt (_d : Loaded b W S w Λ) (α : Fin 6 → ℝ) :=
  Angular.speed x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (Mixed.clock α)

variable (d₀ : Loaded b W S w Λ) {y : ℝ}

def corrected (α : Fin 6 → ℝ) (y : ℝ) (X : ℝ → Species.Phase → ℝ) (s : ℝ) :=
  moving d₀ α s + y⁻¹ • X (y*s)

def witness (α : Fin 6 → ℝ) (y : ℝ) (X : ℝ → Species.Phase → ℝ) (γ : ℝ) :=
  testShift (corrected d₀ α y X) 0 γ

theorem witness_eval (p : 0 < γ) (u : s ∈ Icc (0:ℝ) 1) :
    eval (witness d₀ α y X γ) s = corrected d₀ α y X (s+γ) := by
  rw [witness,shift_eval _ _ p u,smul_zero,add_zero]

theorem witness_smooth (h : Exposure.Profile X) (p : 0 < γ) (u : ∀ i, 0 ≤ α i) (i : Fin 6) :
    ContDiff ℝ 1 (witness d₀ α y X γ i) := by
  refine shift_smooth test_zero p (fun s e j z => ?_) i
  exact (angular_joint d₀.profile.data u e j z).add
    (contDiffAt_const (c:=y⁻¹) |>.mul (((h.smooth j).comp
      (show ContDiff ℝ ∞ (fun v : ℝ × Space × Space => (y*v.1,v.2)) by fun_prop)).of_le
        (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt)

theorem witness_compact (h : Exposure.Profile X) (p : 0 < γ) (i : Fin 6) :
    HasCompactSupport (witness d₀ α y X γ i) := by
  obtain ⟨R,_,a⟩ := h.cylinder
  obtain ⟨A,_,b'⟩ := angular_cylinder d₀.profile.data
  refine shift_compact test_zero p ((cylinder_compact A b.Rₘ).union (cylinder_compact R R))
    (fun s z e => ?_) i
  rw [corrected,Pi.add_apply,Pi.smul_apply,moving,(b' _ _ _ (fun k => e (Or.inl k))).1,
    (a _ _ (fun k => e (Or.inr k))).1,smul_zero,zero_add]

theorem witness_speed (h : Exposure.Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (z : Species.Phase) :
    HasDerivAt (fun t => eval (witness d₀ α y X γ) t z)
      ((speedAt d₀ α (s+γ) + (forced X (y*(s+γ)) + lap (X (y*(s+γ))))) z) s := by
  let r := y*(s+γ)
  have v := (speed_ode x (chargeUnit ε) (J.state w Λ (S (w/Λ))) (Mixed.clock α) (s+γ) z).comp_add_const s γ
  have m : HasDerivAt (fun t => y*(t+γ)) y s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).add_const γ).const_mul y
  have j := (((h.time z).differentiable (by simp) r).hasDerivAt.comp s m).const_mul y⁻¹
  rw [mul_comm _ y,inv_mul_cancel_left₀ q.ne'] at j
  rw [Pi.add_apply,Pi.add_apply,Exposure.forced,sub_add_cancel]
  apply (v.add j).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds u] with t ht
  rw [witness_eval _ p (Ioo_subset_Icc_self ht)]
  rfl

theorem witness_stream (u₀ : ∀ i, 0 ≤ α i) (h : Exposure.Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field) :
    let r := y*(s+γ)
    let A := Angular.advect (chargeUnit ε) (D.val s) (H.val s)
    eval (stream masses (charges (chargeUnit ε)) D H (witness d₀ α y X γ)) s =
      speedAt d₀ α (s+γ) + (forced X r + lap (X r)) +
        (A (moving d₀ α (s+γ)) + y⁻¹ • A (X r)) := by
  intro r A
  rw [stream_split (witness_smooth d₀ h p u₀) (witness_speed d₀ h p q u),
    witness_eval d₀ p (Ioo_subset_Icc_self u),corrected]
  exact congrArg (_ + ·)
    (advect_linear (angular_test d₀.profile.data u₀ (add_pos u.1 p))
      (h.test r) _ _ _ _)

theorem corrected_right (h : Exposure.Profile X) (q : ∀ i, 0 ≤ α i) (y : ℝ) (u : 0 ≤ t) (p : 0 < η) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), Angular.Bound
      (corrected d₀ α y X (t+γ) - corrected d₀ α y X t) η := by
  filter_upwards [angular_right d₀.profile.data q (half_pos p) t u,
    h.right y t (half_pos p)] with γ a j
  rw [corrected,corrected,add_sub_add_comm]
  exact (a.add j).mono (add_halves _).le

theorem initial (h : Exposure.Profile X) (q : ∀ i, 0 ≤ α i) (y : ℝ) (p : 0 < η)
    {a : ℝ} (start : Angular.Bound (X 0) a) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ f : ℝ → Species.Total,
      ⇑(f 0) =ᵐ[Species.ν] launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) →
      Angular.size (Angular.discrepancy f (witness d₀ α y X γ) 0) ≤ η + |y⁻¹| * a := by
  filter_upwards [corrected_right d₀ h q y le_rfl p,self_mem_nhdsWithin] with γ c z f e
  rw [Angular.discrepancy,witness_eval _ z (by norm_num)]
  have key := c.add (start.smul y⁻¹)
  rw [show corrected d₀ α y X 0 = launch x (chargeUnit ε) (J.state w Λ (S (w/Λ))) +
    y⁻¹ • X 0 by rw [corrected,moving,Angular.angular_zero,mul_zero],← sub_sub,
    sub_add_cancel] at key
  exact (key.swap.congr (e.symm.sub EventuallyEq.rfl)).le

variable {Q : ℝ → Cell → Cell} {ρ M₀ N P : ℝ}
    {a : Rel.Mild.Source (charges (chargeUnit ε)) 10 ρ M₀ N P Q}

theorem witness_defect (z : ∀ i, 0 ≤ α i) (h : Exposure.Profile X) (p : 0 < γ) (q : 0 < y)
    (u : s ∈ Ioo (0:ℝ) 1) (D H : Flight.Field)
    (δ : ℝ) (f : ℝ → Species.Total) (C P : Species.Phase → ℝ) :
    let r := y*(s+γ)
    let A := Angular.advect (chargeUnit ε) (D.val s) (H.val s)
    let U := moving d₀ α (s+γ)
    Angular.defect a (Mixed.clock α) masses D H δ f (witness d₀ α y X γ) s =
      (collision a s (f s) - C) + (C - P - forced X r + (y⁻¹ • jump (Mixed.clock α) δ (X r) - lap (X r))) +
      (jump (Mixed.clock α) δ U - speedAt d₀ α (s+γ)) -
      (A U - P) -
      y⁻¹ • A (X r) := by
  intro r A U
  rw [Angular.defect,witness_stream d₀ z h p q u,witness_eval d₀ p (Ioo_subset_Icc_self u),
    corrected,jump_linear]
  unfold A U r collision Discrepancy.Comparison.reaction
  abel
end Spectral

end Release

end Wave
end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
