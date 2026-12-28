/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFrames

/-! # Summing local convergence of the six phase-space slots -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

open Discrepancy
variable {τ β : ℝ} {Y : Fin 6 → Spacetime → Space → ℝ}
    {V : Spacetime → Frame} {Z : Spacetime → ℝ} {x : Space}
variable {T₀ : ℕ → ℝ} {f₀ : ℕ → ℝ → Total} {g₀ : Fin 6 → Spacetime → Space → ℝ}
    {b₀ : ℕ → Space} {z₀ ι : ℕ → ℕ} {G₀ : Fin 6 → ℕ → Spacetime → Space → ℝ}
    {σ : Sensors} {P : Parameters}

variable {P₀ : ℕ → Fin 6 → Spacetime → Space → ℝ}

theorem phase_sum (a : ∀ i, Flat.Bulk τ L (canvas τ)
    (fun n z => P₀ n i z.1 z.2 - Y i z.1 z.2)) :
    (∀ n, Integrable (phaseGap L (P₀ n) Y) (region₀ τ)) ∧
    Tendsto (fun n => ∫ z, phaseGap L (P₀ n) Y z ∂region₀ τ) atTop (𝓝 0) := by
  let g (i : Fin 6) (n : ℕ) (z : XP) := P₀ n i z.1 z.2 - Y i z.1 z.2
  let c (i : Fin 6) (n : ℕ) (z : Spacetime) :=
    ∫ p in closedBall (0:Space) L, |g i n (z,p)|
  have j (i n) : Integrable (c i n) (region₀ τ) := ((a i).int n).abs.integral_prod_left
  refine ⟨fun n => integrable_finsetSum Finset.univ (f:=fun i => c i n) (fun i _ => j i n),?_⟩
  have l (i : Fin 6) : Tendsto (fun n => ∫ z, c i n z ∂region₀ τ) atTop (𝓝 0) := by
    refine (a i).lim.congr (fun n => ?_)
    exact integral_prod _ ((a i).int n).abs
  have h := tendsto_finsetSum Finset.univ (fun i _ => l i)
  rw [Finset.sum_const_zero] at h
  exact h.congr fun n => (integral_finsetSum Finset.univ
    (f:=fun i => c i n) (fun i _ => j i n)).symm

def fieldError (D H : Flight.Field) (x : Space) (V : Spacetime → Frame) (z : Spacetime) :=
  ‖D.val z.fst (x+z.snd) - (V z).1‖ + ‖H.val z.fst (x+z.snd) - (V z).2.1‖

structure FrameLimit (τ A β : ℝ) (V : Spacetime → Frame) (Y : Fin 6 → Spacetime → Space → ℝ) :
    Prop where
  int : Integrable V (region₀ τ)
  electric : ∀ᵐ z ∂region₀ τ, ‖(V z).1‖ ≤ β
  support : ∀ᵐ z ∂region₀ τ, ∀ᵐ p ∂Species.μ, p.2 ∉ closedBall 0 A → (V z).2.2 p = 0
  rep : ∀ᵐ z ∂region₀ τ, ∀ i, ∀ᵐ p, Y i z p = (V z).2.2 (i,p)

theorem FrameLimit.field_int (a : FrameLimit τ A β V Y) (D H : Flight.Field) (x : Space) :
    Integrable (fieldError D H x V) (region₀ τ) := by
  have j (D : Flight.Field) : Integrable (fun z : Spacetime => D.val z.fst (x+z.snd))
      (region₀ τ) :=
    Integrable.of_bound ((D.cont.comp (show Continuous
      (fun z : Spacetime => (z.fst,x+z.snd)) by fun_prop)).aestronglyMeasurable) D.bound
      (ae_of_all _ fun _ => D.size _ _)
  exact ((j D).sub a.int.fst).norm.add ((j H).sub a.int.snd.fst).norm

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
