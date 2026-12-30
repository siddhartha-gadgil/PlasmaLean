/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltPriceNearby

/-! # Reparametrization of the detector and the sign of the return frequency -/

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


namespace Sensor
open Real Forms Contract

namespace Collar
open Design.RationalStellarator Newton
open scoped Manifold

variable {R z S w : ℝ → ℝ → ℝ} {K : Plane → Space} {P : Plane → ℝ}
variable {Ω : Set Space} {G Y : Space → Space} {a b c r s κ ξ η : ℝ}

theorem Active.relabel {J X Y : Plane → Space}
    (e : range K ⊆ range J) (i : ∀ q, G (K q) = X q)
    {H : Space → Space} (t : ∀ q, H (K q) = Y q)
    (a : Active X Y) : Active (G ∘ J) (H ∘ J) := by
  intro v n
  obtain ⟨q,b⟩ := a v n
  obtain ⟨p,l⟩ := e (mem_range_self q)
  exact ⟨p,by simpa only [Function.comp_apply,l,i,t] using b⟩

def Sees (o : CurvedFace) : Prop :=
  Active (o.X ∘ o.toTestFace.map) (o.Y ∘ o.toTestFace.map)

theorem gap (o : CurvedFace) {q : Plane} (p : K q ∈ range o.toTestFace.map)
    (l : ℝ) : o.Y (K q) ≠ l • o.X (K q) := by
  obtain ⟨U,V,_,_,i,j,b,_⟩ := o.frame
  obtain ⟨u,m⟩ := p
  rw [← m]
  intro h
  have e : V u = l • U u := o.emb.immersion u (by rw [j,map_smul,i]; exact h)
  apply b u
  rw [e]
  simp only [InvariantGraph.area,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem sign {y : ℝ} (l : 1/3 ≤ |κ|) (n : |y-κ| < 1/4) (h : 0 < κ*b) : 0 < b*y := by
  obtain ⟨i,j⟩ := abs_lt.mp n
  rcases mul_pos_iff.mp h with ⟨p,q⟩ | ⟨p,q⟩
  · rw [abs_of_pos p] at l
    exact mul_pos q (by linarith)
  rw [abs_of_neg p] at l
  exact mul_pos_of_neg_of_neg q (by linarith)

end Collar

end Sensor
end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
