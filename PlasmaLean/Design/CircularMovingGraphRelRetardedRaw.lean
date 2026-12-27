/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelRetardedTransfer
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffScalar

/-! # Transferring the regularizer to the final test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff



def eMap (e w : Space) : Pair →L[ℝ] Pair :=
  let L := (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ Space)
  (-L).prod ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight e + L.smulRight w)

def bMap (e : Space) : Pair →L[ℝ] Pair :=
  (0 : Pair →L[ℝ] ℝ).prod ((crossBilinear e).comp (ContinuousLinearMap.snd ℝ ℝ Space))

theorem eMap_eval (e w : Space) (z : Pair) :
    eMap e w z = (-⟪z.2,e⟫,z.1 • e + ⟪z.2,e⟫ • w) := by
  rw [real_inner_comm]
  rfl

theorem bMap_eval (e : Space) (z : Pair) : bMap e z = (0,cross e z.2) := rfl

variable (m q : Fin 6 → ℝ)
theorem packet_eval (f : Total) (z : Phase) :
    packet m q f z = f z • (q z.2.1,q z.2.1 • V (m z.2.1) z.2.2) := by
  have re (x : Space) : readE (Species.electric x) = x := by
    ext i
    fin_cases i <;> simp [readE, Species.electric]
  simp only [packet,Species.weighted,Species.weight,map_smul,re]
  rfl

variable (pm : ∀ i, 0 < m i) (k : MaxwellGroup.Kernel)
include pm
theorem raw_e {a : Space → ℝ} (c : ContDiff ℝ 1 a) (h : HasCompactSupport a)
    (e : Space) (t s : ℝ) (θ : Ray) (f : Total) :
    (∫ x, ePiece a e (localJ m q pm k f) (localQ q k f) (t-s) θ x) =
      moment (light (mix k a) t θ (charge m q e) (electric m q e)) s f := by
  refine Eq.trans ?_ ((transfer k m q pm c h (t-s) ((t-s) • (θ:Space)) f (eMap e θ)).trans ?_)
  · simp only [ePiece,tester_eval,eMap_eval,mul_neg,neg_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [packet_eval,map_smul,map_smul,eMap_eval]
  simp only [tester_eval,smul_eq_mul,eval,light,charge,electric,smul_add,mul_smul,
    real_inner_smul_left]

theorem raw_b {a : Space → ℝ} (c : ContDiff ℝ 1 a) (h : HasCompactSupport a)
    (e : Space) (t s : ℝ) (θ : Ray) (f : Total) :
    (∫ x, bPiece a e (localJ m q pm k f) (t-s) θ x) =
      moment (light (mix k a) t θ 0 (magnetic m q e)) s f := by
  refine Eq.trans ?_ ((transfer k m q pm c h (t-s) ((t-s) • (θ:Space)) f (bMap e)).trans ?_)
  · simp only [bPiece,tester_eval,bMap_eval,mul_zero,zero_add]
  apply integral_congr_ae
  filter_upwards with z
  rw [packet_eval,map_smul,map_smul,bMap_eval]
  simp only [tester_eval,smul_eq_mul,eval,light,magnetic,Pi.zero_apply,← crossBilinear_apply,map_smul]

end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
