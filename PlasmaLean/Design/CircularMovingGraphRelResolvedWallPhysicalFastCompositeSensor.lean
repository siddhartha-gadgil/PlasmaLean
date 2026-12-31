/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositePower
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRevenueUniform

/-! # The charged sensor estimate on all four comparison states -/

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

namespace Charged
variable {G g : Cell → ℝ} {C : ℝ≥0}

theorem Blind.meter (i : Blind G) (l : LipschitzWith C G)
    (q : ∀ {U}, Packed b.P (b.P.A+10*b.N) L U → G U = g U) :
    PulseRead b L g := by
  let M := Species.μ.real (allSlots L)
  have m : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨C*Real.sqrt M,by positivity,?_⟩
  intro X U η a e k
  let f := ⇑(erase X) - ⇑(erase U)
  have h : Bound f η := k
  let Q := fun z => G (atPoint X z) - G (atPoint U z)
  have u : StronglyMeasurable Q := by
    have j (T : Total) : StronglyMeasurable (atPoint T) :=
      Lp.stronglyMeasurable (RelFiber.curry ENNReal.one_ne_top T)
    exact (l.continuous.comp_stronglyMeasurable (j _)).sub
      (l.continuous.comp_stronglyMeasurable (j _))
  have p := h.mem.integrable_sq
  have v : Integrable (fun x => (C:ℝ)^2*(M*∫ y, f (x,y)^2 ∂Species.μ)) :=
    (p.integral_prod_left.const_mul M).const_mul _
  have w : ∀ᵐ z : Space, (Q z)^2 ≤ (C:ℝ)^2*(M*∫ y, f (z,y)^2 ∂Species.μ) := by
    filter_upwards [a.pack,e.pack,p.prod_right_ae,
      Measure.ae_ae_of_ae_prod (erase_eq X), Measure.ae_ae_of_ae_prod (erase_eq U),
      RelFiber.curry_ae ENNReal.one_ne_top X,RelFiber.curry_ae ENNReal.one_ne_top U]
        with z x y r g o c t
    refine (i.cell (g:=fun p => f (z,p)) l (Operation.cover x) (Operation.cover y)
      ?_ r.integrableOn).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (setIntegral_le_integral r
          (ae_of_all _ fun _ => sq_nonneg _)) m) (sq_nonneg _))
    filter_upwards [g,o,c,t] with p v w j k
    change atPoint X z p = X (z,p) at j
    change atPoint U z p = U (z,p) at k
    unfold f
    rw [Pi.sub_apply,v,w,j,k]
    by_cases a : p.1 = 5 <;> simp [a]
  have a₀ : Integrable (fun z => Q z ^2) := by
    refine v.mono' (u.aestronglyMeasurable.pow 2) ?_
    filter_upwards [w] with z h
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have j : Across Q (C * Real.sqrt M * η) := by
    refine ⟨(memLp_two_iff_integrable_sq u.aestronglyMeasurable).mpr a₀,?_⟩
    refine (integral_mono_ae a₀ v w).trans ?_
    rw [integral_const_mul,integral_const_mul,← integral_prod _ p,
      mul_pow,mul_pow,Real.sq_sqrt m,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.integral m) (sq_nonneg _)
  apply j.congr
  filter_upwards [a.pack,e.pack] with z u v
  exact congrArg₂ (· - ·) (q u) (q v)

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
