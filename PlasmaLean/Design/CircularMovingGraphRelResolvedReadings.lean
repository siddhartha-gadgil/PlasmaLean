/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedLines

/-! # Launch and all-time pointwise representatives without changes to the Maxwell state -/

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
variable {τ β c e M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x e M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial MeteredRun LocalEnergy

namespace BalancedPulse
variable (d : BalancedPulse b W S w Λ L F hi rate)

/-- A representative of the full self field, including the smooth
pointwise launch on the entire space. -/
def state (t : ℝ) : Space → Fiber :=
  if t = 0 then MaxwellGroup.magnetic ∘ Traces.physical v w Λ else d.snapshot t

def E (t : ℝ) := readE ∘ d.state t

def B (t : ℝ) := (readB ∘ d.state t) + (v.H ∘ Dilation.back Λ)

theorem state_ae (cover : Covers b y) (g : d.evolution.Traced z)
    (sg : Sample.Singular L rate) {t : ℝ} (ht : t ∈ Icc 0 10) :
    d.state t =ᵐ[volume] forced (field v d.width d.length) (fun s => -d.evolution.J s) t := by
  by_cases i : t = 0
  · subst t
    rw [state,ite_eq_left rfl,MaxwellGroup.initial]
    exact EventuallyEq.symm (field_ae v d.width d.length)
  rw [state,ite_eq_right i]
  exact d.snapshot_ae cover g sg ht

theorem state_initial : d.E 0 = 0 ∧ d.B 0 = LaunchStress.magnetic v w Λ := by
  constructor <;> funext a <;>
    simp only [E,B,state,ite_true,Function.comp_apply,Pi.add_apply,read_electric,read_magnetic]
  all_goals rfl

theorem E_off (t : ℝ) : EqOn (d.E t) 0 (shield v W w Λ) := by
  intro a i
  by_cases h : t = 0
  · rw [h,d.state_initial.1]
  rw [E,state,ite_eq_right h]
  exact (d.quiet_fields t i).1

theorem B_off (t : ℝ) : EqOn (d.B t) (d.magneticAt t) (shield v W w Λ) := by
  intro a i
  by_cases h : t = 0
  · rw [h,d.state_initial.2]
    exact (d.quiet_fields 0 i).2.symm
  rw [B,state,ite_eq_right h]
  rfl

theorem B_vacuum {U : Set Space} {t : ℝ} (s : U ⊆ shield v W w Λ)
    (h : VacuumField U (d.magneticAt t)) : VacuumField U (d.B t) := by
  have e := (d.B_off t).mono s
  refine ⟨h.isOpen,h.contDiffOn.congr e,?_,?_⟩
  · intro x i
    rw [fieldDiv,(e.eventuallyEq_of_mem (h.isOpen.mem_nhds i)).fderiv_eq,
      ← fieldDiv,h.div_eq_zero x i]
  intro x i
  rw [fieldCurl,(e.eventuallyEq_of_mem (h.isOpen.mem_nhds i)).fderiv_eq,
    ← fieldCurl,h.curl_eq_zero x i]

theorem B_transform (q : ToriClear v W w Λ) (t μ φ ψ : ℝ) (p : 0 < μ) :
    EmbeddedCurrentFreeTransform μ (d.B t)
      {⟨Λ • v.pair.R,Λ • v.pair.z,v.u₁.ι,φ⟩,⟨Λ • v.pair.S,Λ • v.pair.w,v.u₂.ι,ψ⟩} 0 (1/3) := by
  by_cases h : t = 0
  · rw [h,d.state_initial.2]
    exact d.initial.transform μ φ ψ p
  rw [B,state,ite_eq_right h]
  exact d.transform q t μ φ ψ p

end BalancedPulse

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
