/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellProbe

/-! # Distributional charge continuity for tensor tests -/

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

def balance (ψ : ℝ × Space → ℝ) (ρ : Spacetime → ℝ) (J : Spacetime → Space)
    (z : Spacetime) := fderiv ℝ ψ (z.fst,z.snd) (ρ z,J z)

def Conserved (t : ℝ) (D : Set Space) (ρ : Spacetime → ℝ) (J : Spacetime → Space) :=
  ∀ ψ : ℝ × Space → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    (∀ x, ψ (t,x) = 0) → (∀ s ∈ Icc 0 t, ∀ x ∉ D, ψ (s,x) = 0) →
    Integrable (balance ψ ρ J) (tube t D) ∧ (∫ z in sectionSet t D, balance ψ ρ J z) = 0

private theorem integrated_pair {A : Space → ℝ} {B : Space → Space} {Z : Space → ℝ}
    {μ : Measure Space} (a : Integrable A μ) (b : Integrable B μ) (z : Integrable Z μ)
    (d : (ℝ × Space) →L[ℝ] ℝ) (s : ℝ) :
    (∫ p, d (A p,B p) + s * Z p ∂μ) =
      d (∫ p, A p ∂μ,∫ p, B p ∂μ) + s * ∫ p, Z p ∂μ := by
  have h : (∫ p, (A p,B p) ∂μ) = (∫ p, A p ∂μ,∫ p, B p ∂μ) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℝ ℝ Space).integral_comp_comm (a.prodMk b)).symm
    · exact ((ContinuousLinearMap.snd ℝ ℝ Space).integral_comp_comm (a.prodMk b)).symm
  rw [integral_add (d.integrable_comp (a.prodMk b)) (z.const_mul s),
    d.integral_comp_comm (a.prodMk b),h,integral_const_mul]

theorem charge_slice (pm : ∀ i, 0 < m i) (f : FinitePhase t R D F)
    (q : FinitePhase t R D Q) (c : ContDiff ℝ 1 ψ)
    (n : ∀ᵐ x ∂tube t D, densityOf (charges e) R Q x = 0) :
    ∀ᵐ x ∂tube t D, (∑ i, ∫ p in closedBall (0:Space) R,
      equation m rate F Q G (Column.tensor ψ (probe R e)) i (x,p)) =
      balance ψ (densityOf (charges e) R F) (currentOf m (charges e) R F) x := by
  filter_upwards [n,ae_all_iff.mpr (fun i => (f i).prod_right_ae),
    ae_all_iff.mpr (fun i => (q i).prod_right_ae),
    ae_all_iff.mpr (fun i => (momentum_int f pm (charges e) i).prod_right_ae)] with x nx fx qx bx
  let Dₓ := fderiv ℝ ψ (x.fst,x.snd)
  let a := fun i => ∫ p in closedBall (0:Space) R, F i (x,p) * charges e i
  let b := fun i => ∫ p in closedBall (0:Space) R, F i (x,p) • chargeFlow m (charges e) i p
  let z := fun i => ∫ p in closedBall (0:Space) R, Q i (x,p) * charges e i
  trans ∑ i, (Dₓ (a i,b i) + ψ (x.fst,x.snd) * z i)
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine (integral_congr_ae ?_).trans
      (integrated_pair ((fx i).mul_const (charges e i)) (bx i) ((qx i).mul_const (charges e i))
        Dₓ (ψ (x.fst,x.snd)))
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p hp
    exact equation_charge c i (x,p) hp
  · have y : (∑ i, (a i,b i)) =
        (densityOf (charges e) R F x,currentOf m (charges e) R F x) := by
      apply Prod.ext
      · rw [Prod.fst_sum]; rfl
      · rw [Prod.snd_sum]; rfl
    rw [Finset.sum_add_distrib,← map_sum,← Finset.mul_sum,y,
      show ∑ i, z i = 0 from nx,mul_zero,add_zero]
    rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
