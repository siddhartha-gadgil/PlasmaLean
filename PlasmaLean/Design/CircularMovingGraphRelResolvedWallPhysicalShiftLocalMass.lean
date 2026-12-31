/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalShiftLocalBand

/-! # Normal occupation at widths of order the inverse charged rate -/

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
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Angular Pulse.Every
open Discrepancy.Rays
open Average (Spacetime)

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

variable {K : ℝ} {d : Loaded b W S w Λ}
    {η τ₀ : ℝ} {χ : Weight}

open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint Occupation.Variable Orbit
open WallDiffusion

namespace Shift
variable {U D : Set Space} {i : Fin 4} {P E : Measure Book} {δ l A C : ℝ}
    {Q : Fin 4 → Measure Book}

open WallDiffusion.Touch Fast
variable {G V J₀ : Set Space} {s t n R σ : ℝ}

theorem Local.mass (j : Local U (gas b W Λ)) (c₀ : Charged.Controlled d L hi)
    (h : Chamber d L hi) (cover : Covers b y) (f : L ≤ F) (mw : MeasurableSet W) (i : Fin 4) :
    ∃ n > (0 : ℝ), ∃ a > (0 : ℝ), ∃ H > (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ T : Set Gross.Tree.Kinetic.State, MeasurableSet T ∧ Band j.ζ j.φ δ n T ∧
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / δ ≤ α i) →
    ∀ {K} (r : Physical d L hi α K), Cuts.Regular (domain b.R Λ) →
      a * δ ≤ (occupied (domain b.R Λ) r.system i 0 10).real T := by
  obtain ⟨B,m,z,n,p,w,c,u,l⟩ := Occupy.mass c₀ h cover f mw i _ j.regular
  obtain ⟨V,o,e,g,k⟩ := j.normal z p w
  obtain ⟨a,v,t⟩ := j.lower o e
  obtain ⟨H,pH,bound⟩ := l a v
  refine ⟨n,p,c * a,mul_pos u v,H,pH,?_⟩
  filter_upwards [t,eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one)] with δ b₀ pe d₀
  change 0 < δ at pe
  obtain ⟨A,mA,r,s,hA⟩ := b₀
  refine ⟨{z | z.1 ∈ Icc (1:ℝ) 10 ∧ z.2.1 ∈ A ∧ z.2.2 ∈ B},
    (measurableSet_Icc.preimage measurable_fst).inter
    ((mA.preimage measurable_snd.fst).inter (m.preimage measurable_snd.snd)),?_,?_⟩
  · exact fun z a => ⟨(s _ a.2.1).1,(s _ a.2.1).2,k _ (r a.2.1) _ a.2.2⟩
  intro α pos hi' K R reg
  have a₀ : A ⊆ gas b W Λ := r.trans g
  have em : Real.sqrt δ ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr pe,Real.sqrt_le_one.mpr (le_of_lt d₀)⟩
  have test := bound _ em α pos (by rwa [Real.sq_sqrt pe.le]) R reg mA
    (a₀.trans inter_subset_left) (by rintro _ ⟨x,hx,rfl⟩; exact (a₀ hx).2)
    (by rwa [Real.sq_sqrt pe.le])
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hA u.le).trans test

end Shift

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
