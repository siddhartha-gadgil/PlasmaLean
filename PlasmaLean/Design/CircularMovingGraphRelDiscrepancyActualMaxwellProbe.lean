/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellRep

/-! # The charge probe removes force and angular terms pointwise -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t R e : ℝ} {D : Set Space} {m : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {F Q : Slots ℝ} {G : Slots Space} {ψ : ℝ × Space → ℝ} {init : Space → Cell}

def probe (R e : ℝ) := Kinetic.truncate R (Kinetic.chargeTest e)

private theorem stagnant (R e : ℝ) (rate : Fin 6 → ℝ → ℝ) (i : Fin 6) (y : XP) :
    test (lapWeight rate (Column.tensor ψ (probe R e))) i y = 0 := by
  change rate i ‖y.2‖ * AngleTest.lap
    (fun p => ψ (y.1.fst,y.1.snd) * probe R e (i,p)) y.2 = 0
  rw [Column.lap_scale]
  have z := Kinetic.truncate_lap (f := Kinetic.chargeTest e) R
    (fun _ _ _ _ => rfl) (i,y.2)
  rw [show AngleTest.lap (fun p => probe R e (i,p)) y.2 = 0 from z,mul_zero,mul_zero]

private theorem derivative (c : ContDiff ℝ 1 ψ) (i : Fin 6) (y : XP)
    (h : y.2 ∈ closedBall (0:Space) R) (a : ℝ) (v w : Space) :
    fderiv ℝ (Column.tensor ψ (probe R e) i) (unpack y) (a,a • v,w) =
      fderiv ℝ ψ (y.1.fst,y.1.snd) (a * charges e i,a • (charges e i • v)) := by
  let tx := (ContinuousLinearMap.fst ℝ ℝ Point).prod
    ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point))
  have j : Column.tensor ψ (probe R e) i =ᶠ[𝓝 (unpack y)]
      fun z => charges e i * ψ (tx z) := by
    have p : Continuous (fun z : ℝ × Point => z.2.2) := continuous_snd.snd
    filter_upwards [p.continuousAt (x := unpack y) (isOpen_ball.mem_nhds
      (closedBall_subset_ball (lt_add_one R) h))] with z hz
    have q := Rel.Transfer.Window.outer_plateau 0 le_rfl (R+1) z.2.2
      (mem_ball_zero_iff.mp hz).le
    change ψ (tx z) * (Rel.Transfer.Window.outerGate (R+1) z.2.2 * charges e i) = _
    rw [show Rel.Transfer.Window.outerGate (R+1) z.2.2 = 1 from q,one_mul,mul_comm]
  have dx := (c.differentiable one_ne_zero (tx (unpack y))).hasFDerivAt.comp (unpack y)
    tx.hasFDerivAt
  rw [j.fderiv_eq]
  erw [(dx.const_mul (charges e i)).fderiv]
  change charges e i * fderiv ℝ ψ (y.1.fst,y.1.snd) (a,a • v) = _
  rw [show (a * charges e i,a • (charges e i • v)) =
    charges e i • (a,a • v) by rw [Prod.smul_mk,smul_eq_mul,mul_comm,smul_comm],map_smul]
  rfl

theorem equation_charge (c : ContDiff ℝ 1 ψ) (i : Fin 6) (y : XP)
    (h : y.2 ∈ closedBall (0:Space) R) :
    equation m rate F Q G (Column.tensor ψ (probe R e)) i y =
      fderiv ℝ ψ (y.1.fst,y.1.snd)
        (F i y * charges e i,F i y • chargeFlow m (charges e) i y.2) +
      ψ (y.1.fst,y.1.snd) * (Q i y * charges e i) := by
  have z : test (Column.tensor ψ (probe R e)) i y =
      ψ (y.1.fst,y.1.snd) * charges e i :=
    congrArg (fun a => ψ (y.1.fst,y.1.snd) * a)
      (Kinetic.truncate_eq (y:=(i,y.2)) (Kinetic.chargeTest e) h)
  rw [equation,stagnant,mul_zero,add_zero,z,derivative c i y h,mul_left_comm (Q i y)]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
