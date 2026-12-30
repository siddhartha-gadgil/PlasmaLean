/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceEulerAffine

/-! # The full phase and time marked Rice formula -/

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
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A D : Set Space} {i : Fin 4} {n : Space} {ℓ : ℝ}
open Gross.Tree.Kinetic
namespace Orbit.Magnetic.Passage

namespace Rice
open Gross Gross.Tree Gross.Transition
open CoilControl.Newton Sheet
open scoped Classical
variable {X : Gross.Angle → Space} {R Z : ℝ → ℝ → ℝ} {σ : ℝ}

namespace Tally
variable {Y : SI.System W} {P : Measure Kinetic.Book} {z : Kinetic.Book}
  {g : Kinetic.State → ℝ} {U : Transition.Jet Kinetic.State}

variable {k : Preparation} {g' : Kinetic.State → ℝ} {C : ℝ}

/-- A marked count converges on individual tracks almost everywhere and
has the indicated finite ensemble integral. -/
structure Trace (A : Set Space) (σ : ℝ) (P : Measure Kinetic.Book)
    (g : Kinetic.State → ℝ) (value : ℝ) : Prop where
  converges : ∀ᵐ z ∂P, Tendsto (fun n => grid A σ g (mesh n) z) atTop (𝓝 (marked A σ g z))
  integrable : Integrable (marked A σ g) P
  mean : (∫ z, marked A σ g z ∂P) = value

theorem flux_affine (j : Chart A X) (x : Zone k c 1) (i : Fin 4) (σ : ℝ)
    (c : Continuous g') (l : ∀ s, g s = 2*C * g' s - C) :
    flux j x i σ g = 2*C * flux j x i σ g' - C * flux j x i σ (fun _ => 1) := by
  have a {f : Kinetic.State → ℝ} (h : Continuous f) :
      IntegrableOn (fun z => faceWeight x X i z *
        (max (j.speed i σ z) 0 * f (Chart.mark X z))) (block x i ×ˢ Gross.angles) :=
    incident_int (block_compact x i) ((faceWeight_cont x i j.smooth).mul
      ((j.speed_cont.max continuous_const).mul (h.comp j.mark_cont)))
  rw [flux,flux,flux,← integral_const_mul,← integral_const_mul,
    ← integral_sub ((a c).const_mul (2*C)) ((a (f:=fun _ => 1) continuous_const).const_mul C)]
  apply integral_congr_ae
  filter_upwards with z
  rw [l]
  ring

/-- Every real continuous observable is allowed. Both the chamber and
the incident phase support are compact, so energy need not be clipped. -/
theorem continuous_trace (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (o : protectedSI v W w Λ ⊆ D) (p : Process D r.system i P)
    (upper : (∫⁻ z, passages A σ z ∂P) ≤ ENNReal.ofReal (j.positive x i σ))
    (c : Continuous g) :
    Trace A σ P g (flux j x i σ g) := by
  have a : Budget A σ P := ⟨j.reg.op.measurableSet,(upper.trans_lt ENNReal.ofReal_lt_top).ne⟩
  have k : IsCompact (block x i ×ˢ angularCell) :=
    (block_compact x i).prod (isCompact_Icc.prod isCompact_Icc)
  have b : IsCompact (chamber D r.system i 0 10) :=
    isCompact_Icc.prod (reg.bd.isCompact_closure.prod (isCompact_closedBall _ _))
  obtain ⟨C,u,v,l,w⟩ := compact_fit (b.union (k.image j.mark_cont)) c
  have t := fun s h => l s (Or.inl h)
  obtain ⟨m,n,e⟩ := a.affine p v t w
  refine ⟨m,n,?_⟩
  rw [e,flux_affine j x i σ v w,
    marked_eq j r h reg q o p upper v t (fun z h => l _ (Or.inr ⟨z,h,rfl⟩)),
    marked_eq j r h reg q o p upper (g:=fun _ => 1) continuous_const
      (fun _ _ => ⟨zero_le_one,le_rfl⟩) (fun _ _ => ⟨zero_le_one,le_rfl⟩)]

theorem surface_trace (j : Chart A X) (r : Measurement d) (h : d.Preserved y r.cells)
    (reg : Cuts.Regular D) (q : closure A ⊆ protectedSI v W w Λ)
    (f : Set.range X ⊆ protectedSI v W w Λ) (bd : frontier A ⊆ X '' angularCell)
    (o : protectedSI v W w Λ ⊆ D) (p : Kinetic.Dynamics D r.system i P)
    (s : |σ| = 1) (c : Continuous g) : Trace A σ P g (flux j x i σ g) := by
  apply continuous_trace j r h reg q o p.toProcess _ c
  rw [j.measured r h f i s s]
  exact counted_upper h reg j.reg j.reg.op j.reg.bd q f j.smooth bd p s

end Tally

end Rice
end Orbit.Magnetic.Passage
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
