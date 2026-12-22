/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingSweepControl

/-! # Three-variable analytic extensions for physical travel charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric PlasmaLean.Circular.Construction.Flow.Cauchy

namespace Travel
open ContinuousMultilinearMap

abbrev Input := ℝ × Plane
abbrev Point := ℂ × Angles
abbrev Fn := Point → ℂ

def emb (p : Input) : Point := (p.1,embedPoint p.2)

def jetAxis : Fin 3 → Input := ![(1,0,0),(0,1,0),(0,0,1)]
def jetProj : Fin 3 → Point →L[ℂ] ℂ :=
  ![ContinuousLinearMap.fst ℂ ℂ Angles,
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ Angles),
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ Angles)]

variable {n : ℕ} (p : ContinuousMultilinearMap ℝ (fun _ : Fin n => Input) ℝ)

def liftJet : ContinuousMultilinearMap ℂ (fun _ : Fin n => Point) ℂ :=
  ∑ r : Fin n → Fin 3, (p (fun i => jetAxis (r i)) : ℂ) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun i => jetProj (r i))

theorem liftJet_norm : ‖liftJet p‖ ≤ 3^n * ‖p‖ := by
  have axis (b : Fin 3) : ‖jetAxis b‖ = 1 := by fin_cases b <;> simp [jetAxis,Prod.norm_def]
  have proj (b : Fin 3) : ‖jetProj b‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro w
    fin_cases b <;> simp [jetProj,Prod.norm_def]
  unfold liftJet
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ : Fin n → Fin 3 => ‖p‖) ?_).trans_eq ?_)
  · intro r _
    have hp := p.le_opNorm (fun i => jetAxis (r i))
    simp only [axis, Finset.prod_const_one, mul_one] at hp
    rw [norm_smul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) ?_)
    refine ((ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).norm_compContinuousLinearMap_le
      (E := fun _ => Point) (fun i => jetProj (r i))).trans ?_
    rw [norm_mkPiAlgebra,one_mul]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => proj (r i))
  · simp

theorem liftJet_diag (v : Input) :
    liftJet p (fun _ => emb v) = (p (fun _ => v) : ℂ) := by
  let c (b : Fin 3) : ℝ := ![v.1,v.2.1,v.2.2] b
  have split : ∑ b, c b • jetAxis b = v := by
    ext <;> simp [c,jetAxis,Fin.sum_univ_succ]
  have proj (b : Fin 3) : jetProj b (emb v) = (c b : ℂ) := by fin_cases b <;> rfl
  have eq := p.map_sum (α := fun _ => Fin 3) (fun _ b => c b • jetAxis b)
  simp only [split] at eq
  rw [liftJet, _root_.sum_apply, eq, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [p.map_smul_univ (fun i => c (r i)) (fun i => jetAxis (r i))]
  simp only [_root_.smul_apply, compContinuousLinearMap_apply,
    mkPiAlgebra_apply, proj, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_prod]
  exact mul_comm _ _


end Travel
end Persist
end PlasmaLean.Circular.Construction.Flow
