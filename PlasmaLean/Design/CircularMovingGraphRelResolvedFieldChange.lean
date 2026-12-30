/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPressureCost
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureJoint

/-! # Physical electric and magnetic differences from the same measured fields -/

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
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


def vesselSI (v : Device τ β) (Λ : ℝ) :=
  Dilation.back (SI.light*Λ) ⁻¹' v.W

theorem vessel_meas (v : Device τ β) (Λ : ℝ) : MeasurableSet (vesselSI v Λ) :=
  v.wall.wall.op.measurableSet.preimage (by unfold Dilation.back; fun_prop)

namespace BalancedPulse

def changeNorm (d : BalancedPulse b W S w Λ L F hi rate) (t : ℝ) (a : Space) :=
  ‖forced (field v d.width d.length) (fun s => -d.evolution.J s) t (Spatial.back a) -
    field v d.width d.length (Spatial.back a)‖

theorem field_cost (h : FieldsCompared d K) (ht : t ∈ Icc (0:ℝ) 10) :
    Majorant D (d.changeNorm t) (SI.light^3*K) ∧
    Majorant D (fun a => d.changeNorm t a ^ 2) (SI.light^3*K) :=
  ⟨Majorant.physical (h t ht).first (h t ht).bounds.1 (fun _ => norm_nonneg _),
   Majorant.physical (h t ht).second (h t ht).bounds.2 (fun _ => sq_nonneg _)⟩

end BalancedPulse

def eScale (ε : ℝ) := ‖electricUnit ε‖ * ‖readE‖
def bScale (ε : ℝ) := ‖magneticUnit ε‖ * ‖readB‖

namespace Measurement
variable (r : Measurement d)

theorem field_meas (t : ℝ) : Measurable (r.system.E t) ∧ Measurable (r.system.B t) := by
  obtain ⟨_,o,_,e,b⟩ := r.witness
  have m : Measurable (fun z => (t,Spatial.back z)) := by unfold Spatial.back; fun_prop
  rw [show r.system.E t = _ from funext (e t),show r.system.B t = _ from funext (b t)]
  exact ⟨(o.measE.comp m).const_smul (electricUnit ε),(o.measB.comp m).const_smul (magneticUnit ε)⟩

theorem field_change (ht : t ∈ Icc (0:ℝ) 10) :
    ∀ᵐ a ∂volume.restrict (vesselSI v Λ),
      ‖r.system.E t a - r.system.E 0 a‖ ≤ eScale ε * d.changeNorm t a ∧
      ‖r.system.B t a - r.system.B 0 a‖ ≤ bScale ε * d.changeNorm t a := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 10 := by simp
  filter_upwards [ae_restrict_mem (vessel_meas v Λ),ae_restrict_of_ae (r.fields _ ht),
    ae_restrict_of_ae (r.fields _ hz)] with a ha h j
  obtain ⟨e,m⟩ := h ha
  obtain ⟨p,q⟩ := j ha
  rw [e,p,m,q,MaxwellGroup.initial,← smul_sub,← smul_sub,add_sub_add_right_eq_sub,
    ← map_sub,← map_sub,norm_smul,norm_smul,eScale,bScale,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (readE.le_opNorm _) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (readB.le_opNorm _) (norm_nonneg _)⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
