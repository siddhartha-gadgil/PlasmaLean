/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltImpulse
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTailSplit

/-! # Phase majorants with an integrable low-momentum cost -/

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

namespace Tilt

open RelJump

open Tail

variable {A L C U V₀ B R : ℝ} {g : Total} {K : Space → ℝ} {d : Space → ℝ}
    {a : Space} {Φ : Phase → ℝ}

/-- On the inner ball only an integral bound is needed. Off that ball,
the high-momentum coefficient is charged to the actual population. -/
structure Majorant (A U V₀ : ℝ) (d : Space → ℝ) : Prop where
  pos : ∀ p, 0 ≤ d p
  low : IntegrableOn d (closedBall 0 A)
  price : (∫ p in closedBall 0 A, d p) ≤ U
  high : ∀ p, A < ‖p‖ → d p ≤ V₀
  nonneg : 0 ≤ V₀

theorem Majorant.left (j : Majorant A U V₀ d) : 0 ≤ U :=
  (integral_nonneg j.pos).trans j.price

theorem Majorant.scale (j : Majorant A U V₀ d) (p : 0 ≤ B) :
    Majorant A (B*U) (B*V₀) (fun x => B*d x) := by
  refine ⟨fun x => mul_nonneg p (j.pos x),j.low.const_mul _,?_,
    fun x h => mul_le_mul_of_nonneg_left (j.high x h) p,mul_nonneg p j.nonneg⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left j.price p

theorem Majorant.extend {J : Space → ℝ} (i : Integrable J) (n : ∀ p, 0 ≤ J p)
    (c : (∫ p, J p) ≤ U) (p : 0 ≤ V₀) :
    Majorant A U V₀ (fun x => if ‖x‖ ≤ A then J x else V₀) := by
  have eq : (fun x => if ‖x‖ ≤ A then J x else V₀) =ᵐ[volume.restrict (closedBall (0:Space) A)] J := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x h
    exact ite_eq_left (mem_closedBall_zero_iff.mp h)
  refine ⟨fun x => by split; exact n _; exact p,i.integrableOn.congr eq.symm,?_,
    fun x h => by rw [ite_eq_right h.not_ge],p⟩
  rw [integral_congr_ae eq]
  exact (setIntegral_le_integral i (ae_of_all _ n)).trans c

theorem Majorant.slots (j : Majorant A U V₀ d) (C : ℝ) :
    ∃ g : Species.Momentum → ℝ, Integrable g Species.μ ∧
      (∫ y, g y ∂Species.μ) ≤ 6 * |C| * U ∧ ∀ y, 0 ≤ g y ∧
        (‖y.2‖ ≤ A → g y = |C| * d y.2) := by
  let f := (closedBall (0:Space) A).indicator d
  have i : Integrable f := j.low.integrable_indicator measurableSet_closedBall
  refine ⟨fun y => |C| * f y.2,(i.comp_snd Measure.count).const_mul _,?_,?_⟩
  · rw [integral_const_mul]
    change |C| * (∫ y : Fin 6 × Space, f y.2 ∂Measure.count.prod volume) ≤ _
    rw [integral_prod _ (i.comp_snd Measure.count)]
    simp [f,integral_indicator measurableSet_closedBall]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j.price (by norm_num : (0:ℝ) ≤ 6))
      (abs_nonneg C)).trans_eq (by ring)
  intro y
  exact ⟨mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ => j.pos _) _),
    fun h => congrArg _ (indicator_of_mem (mem_closedBall_zero_iff.mpr h) d)⟩


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
