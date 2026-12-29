/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetTime

/-! # Simultaneous readings of the convolved total field -/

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
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset

variable (d : BalancedPulse b W S w Λ L F hi rate)
open Average

theorem observe_add (k : MaxwellGroup.Kernel) (A B : MaxwellGroup.State) (a : Space) :
    k.observe (A+B) a = k.observe A a + k.observe B a := by
  simp only [MaxwellGroup.Kernel.observe]
  rw [← integral_add (k.observe_int A a) (k.observe_int B a)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add A B] with x j
  rw [j,Pi.add_apply,smul_add]

def initialTotal :=
  field v d.width d.length + coilState (incident_mem v d.length)

def delta (n : ℕ) (t : ℝ) :=
  (d.evolution.k n).blend (firstState d n t + coilState (incident_mem v d.length)) -
    initialTotal d

def Eₙ (n : ℕ) (t : ℝ) :=
  (Species.E (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10) (d.evolution.run n).u).val t

def Bₙ (n : ℕ) (t : ℝ) :=
  (Species.B (d.evolution.k n) (by norm_num : (0:ℝ) ≤ 10)
    (d.evolution.run n).D (d.evolution.run n).u).val t

theorem delta_ae (n : ℕ) (t : ℝ) :
    ∀ᵐ a, readE (delta d n t a) = Eₙ d n t a ∧
      readB (delta d n t a) = Bₙ d n t a - LaunchStress.magnetic v w Λ a := by
  let k := d.evolution.k n
  let g := coilState (incident_mem v d.length)
  let a := field v d.width d.length
  let Y := firstState d n t
  have i := incident_mem v d.length
  filter_upwards [Lp.coeFn_sub (k.blend (Y+g)) (a+g), Lp.coeFn_add a g,
    k.blend_observe (Y+g), field_ae v d.width d.length,coil_ae i] with x e p q c h
  have m : (d.evolution.run n).D.val t x = readB (k.observe g x) := by
    rw [(d.evolution.run n).background,← incident_convolution i k t]
    rfl
  change readE ((k.blend (Y+g) - (a+g)) x) = readE (k.observe Y x) ∧
    readB ((k.blend (Y+g) - (a+g)) x) =
      (readB (k.observe Y x) + (d.evolution.run n).D.val t x) - _
  change a x = _ at c
  change g x = _ at h
  simp only [e,Pi.sub_apply,q,observe_add,p,Pi.add_apply,c,h,map_sub,map_add,
    read_electric,read_magnetic,m,show readE (k.observe g x) = 0 from no_electric i k x,
    sub_zero,add_zero]
  exact ⟨trivial,rfl⟩

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
