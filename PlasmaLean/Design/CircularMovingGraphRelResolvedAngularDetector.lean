/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPlaneBound

/-! # Directional electric measurements on arbitrary spatial subsets -/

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
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}

open LaunchStress

variable (d : BalancedPulse b W S w Λ L F hi rate)


namespace Sensor

variable (D : Set Space) (e : Space)



def regional : Lp ℝ 2 (volume : Measure Space) →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  let f := fun p : Lp ℝ 2 (volume : Measure Space) => ((Lp.memLp p).restrict D).toLp p
  let T : Lp ℝ 2 (volume : Measure Space) →ₗ[ℝ] Lp ℝ 2 (volume.restrict D) :=
    { toFun := f
      map_add' := by
        intro p q
        apply Lp.ext
        filter_upwards [((Lp.memLp (p+q)).restrict D).coeFn_toLp,
          ((Lp.memLp p).restrict D).coeFn_toLp, ((Lp.memLp q).restrict D).coeFn_toLp,
          Lp.coeFn_add (f p) (f q),ae_restrict_of_ae (s:=D) (Lp.coeFn_add p q)]
          with z h i j a b
        exact (h.trans b).trans ((congrArg₂ (·+·) i j).symm.trans a.symm)
      map_smul' := by
        intro c p
        apply Lp.ext
        filter_upwards [((Lp.memLp (c • p)).restrict D).coeFn_toLp,
          ((Lp.memLp p).restrict D).coeFn_toLp,Lp.coeFn_smul c (f p),
          ae_restrict_of_ae (s:=D) (Lp.coeFn_smul c p)] with z h i a b
        exact (h.trans b).trans ((congrArg (c • ·) i).symm.trans a.symm) }
  T.mkContinuous 1 fun p => by
    rw [one_mul,Lp.norm_def,Lp.norm_def]
    change (eLpNorm (⇑(f p)) 2 _).toReal ≤ _
    rw [eLpNorm_congr_ae ((Lp.memLp p).restrict D).coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.memLp p).eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)

def direction : Fiber →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ Space e).comp readE

def probe : MaxwellGroup.State →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
  (regional D).comp ((direction e).compLpL 2 volume)

theorem probe_ae (A : MaxwellGroup.State) :
    ∀ᵐ z ∂volume.restrict D, probe D e A z = ⟪e,readE (A z)⟫ := by
  filter_upwards [((Lp.memLp ((direction e).compLpL 2 volume A)).restrict D).coeFn_toLp,
    ae_restrict_of_ae (s:=D) ((direction e).coeFn_compLpL A)]
    with z g h
  exact g.trans h

end Sensor

end Onset
end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
