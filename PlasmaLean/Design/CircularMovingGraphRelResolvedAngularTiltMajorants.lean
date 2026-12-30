/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltRadius

/-! # Integrated costs of the initial and running angular errors -/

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

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

theorem Control.initial_majorant (h : Control m b rate A L S U V₀ δ g d η θ)
    (v : 0 ≤ V₀) (x : Radius m b c A X) (y : Radius m b c L Y) :
    Majorant A (initialCost A X U) (V₀+Y) (initialCap A X Y V₀ d) := by
  have ex : initialCap A X Y V₀ d =ᵐ[volume.restrict (closedBall (0:Space) A)]
      fun p => d p + X := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with p u
    exact ite_eq_left (mem_closedBall_zero_iff.mp u)
  have px := zero_le_one.trans x.one
  have py := zero_le_one.trans y.one
  have n : ∀ p, 0 ≤ initialCap A X Y V₀ d p := by
    intro p
    unfold initialCap
    split
    · exact add_nonneg (h.nonnegJ p) px
    exact add_nonneg v py
  have i : IntegrableOn (fun _ : Space => X) (closedBall 0 A) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨n,(h.intJ.integrableOn.add i).congr ex.symm,?_,?_,add_nonneg v py⟩
  · rw [integral_congr_ae ex,integral_add h.intJ.integrableOn i,setIntegral_const,smul_eq_mul]
    exact add_le_add ((setIntegral_le_integral h.intJ (ae_of_all _ h.nonnegJ)).trans h.boundJ) le_rfl
  intro p hp
  rw [initialCap,ite_eq_right hp.not_ge]

theorem Control.running_majorant (h : Control m b rate A L S U V₀ δ g d η θ)
    (x : Radius m b c A X) (y : Radius m b c L Y) (t : ξ ∈ Icc 0 S) :
    Majorant A (X * U * η ξ) (Y * θ ξ) (runningCap A X Y d η θ ξ) := by
  have px := zero_le_one.trans x.one
  have py := zero_le_one.trans y.one
  have e : X * U * η ξ = X * (U * η ξ) := mul_assoc _ _ _
  rw [e]
  exact Majorant.extend ((h.intJ.mul_const _).const_mul _)
    (fun p => mul_nonneg px (mul_nonneg (h.nonnegJ _) (h.nonnegH _ t)))
    (by rw [integral_const_mul,integral_mul_const]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.boundJ
          (h.nonnegH _ t)) px)
    (mul_nonneg py (h.nonnegG _ t))


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
