/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetIntegrated

/-! # Separating the observed current difference quotient -/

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
  {r : Measurement dc} {f : ℝ → Species.Phase → ℝ} {H : Species.Phase → ℝ}

def Represents (r : Measurement dc) (f : ℝ → Species.Phase → ℝ) :=
  ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10), MemLp (f t) 2 Species.ν ∧
    ∀ᵐ z, ∀ᵐ m ∂Species.μ, f t (z,m) = r.cells t z m

def quotient {a : Preparation} (x : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ)
    (f : ℝ → Species.Phase → ℝ) (t : ℝ) :=
  defect x q Y α t (f t)

theorem margin (d : BalancedPulse b W S w Λ L F hi rate) : b.Rₘ ≤ L := by
  obtain ⟨_,u,_,_,_,_,_,z,_⟩ := b.compatible
  exact u.trans (z.trans d.room.le)

theorem measured_split (p : ∀ i, 0 ≤ α i) (m : Represents r f) (j : MemLp H 2 Species.ν)
    {U : ℝ → MaxwellGroup.State}
    (a : ∀ t : ℝ, 0 < t → ∀ᵐ z, U t z = ∫ m,
      angularChange x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α t z m ∂Species.μ) :
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 10),
      t⁻¹ • (dc.evolution.J t - current₀ dc) =
        U t + (toCurrent (chargeUnit ε) L H +
          toCurrent (chargeUnit ε) L
            (quotient x (chargeUnit ε) (J.state w Λ (S (w/Λ))) α f t - H)) := by
  filter_upwards [m,r.traces.slices,dc.evolution.whole.current,
    ae_restrict_mem measurableSet_Ioc] with t h k e i
  have s := defect_mem dc.profile.data p i.1.le h.1
  rw [quotient,← subtract _ _ s j]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul t⁻¹ (dc.evolution.J t - current₀ dc),
    Lp.coeFn_sub (dc.evolution.J t) (current₀ dc),
    Lp.coeFn_add (U t) (toCurrent (chargeUnit ε) L _),a t i.1,
    toCurrent_eq (chargeUnit ε) L s,sections s,h.2,k,e,carries dc,
    Species.current_eq masses (charges (chargeUnit ε)) masses_pos dc.profile.data.total,
    Measure.ae_ae_of_ae_prod dc.matching.1,
    (Species.weighted_int masses (charges (chargeUnit ε)) masses_pos
      dc.profile.data.total).prod_right_ae] with z g w₀ y v u q o b₁ b₂ b₃ b₄ b₅ b₆
  unfold Transport.stateAt at b₁
  rw [g,Pi.smul_apply,w₀,Pi.sub_apply,b₂,b₃,b₄,y,Pi.add_apply,v,u,sourceMoment,← b₁]
  exact integrated_split dc.profile.data (margin dc) p i.1 _ o (r.traces.support t z) b₅ b₆ q

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
