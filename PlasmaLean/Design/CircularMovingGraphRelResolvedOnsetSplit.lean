/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetAverageLimit
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularCylinder

/-! # Resolving the full current relative to the angular flow -/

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
variable {a : Preparation} {Z : Zone a c 1} {q R G : ℝ} {Ω : Set Space} {Y : Data}
  (l : SpatialLaunch Z q R G K Ω Y)
  {k : Mode} {i : Fin 6}

def defect (Z : Zone a c 1) (q : ℝ) (Y : Data) (α : Fin 6 → ℝ) (t : ℝ)
    (f : Species.Phase → ℝ) :=
  t⁻¹ • (f - angular Z q Y (fun i z => α i/z^3) t)

variable {f H : Species.Phase → ℝ}

theorem subtract (q L : ℝ) (h : MemLp f 2 Species.ν) (k : MemLp H 2 Species.ν) :
    toCurrent q L f = toCurrent q L H + toCurrent q L (f-H) := by
  apply Lp.ext
  filter_upwards [toCurrent_eq q L h, Lp.coeFn_add (toCurrent q L H) (toCurrent q L (f-H)),
    toCurrent_eq q L k,toCurrent_eq q L (h.sub k),sections k,sections (h.sub k)]
    with x g y u v i j
  rw [g,y,Pi.add_apply,u,v,currentPart,currentPart,currentPart,
    ← integral_add (section_bound q L i).1 (section_bound q L j).1]
  apply integral_congr_ae
  filter_upwards with p
  rw [← add_smul,Pi.sub_apply,add_sub_cancel]

include l

theorem defect_mem (p : ∀ i, 0 ≤ α i) (ht : 0 ≤ t) (h : MemLp f 2 Species.ν) :
    MemLp (defect Z q Y α t f) 2 Species.ν :=
  (h.sub (angular_memLp l (cubic_measurable α) (cubic_nonneg p) 2 ht)).const_smul _

theorem velocity_split (j : R ≤ L) {x : Space} {p : Species.Momentum}
    (h : p.2 ∉ closedBall (0:Space) L → f (x,p) = 0) :
    t⁻¹ • (f (x,p) • Species.weight masses (charges q) p -
      launch Z q Y (x,p) • Species.weight masses (charges q) p) =
      angularChange Z q Y α t x p + defect Z q Y α t f (x,p) • cutoffWeight q L p := by
  by_cases b : p ∈ CapLocal.slab L
  · rw [cutoffWeight,indicator_of_mem b,defect,Pi.smul_apply,Pi.sub_apply,
      angularChange,← sub_smul,smul_smul,smul_eq_mul,← add_smul]
    congr 1
    ring
  have o : p.2 ∉ closedBall (0:Space) L := fun a => b ⟨trivial,a⟩
  have e : launch Z q Y (x,p) = 0 :=
    not_ne_iff.mp fun a => o (mem_closedBall_zero_iff.mpr (((l.support _ a).2).trans j))
  obtain ⟨_,_,a⟩ := angular_cylinder l
  have y := a (fun i z => α i/z^3) t (x,p)
    (fun u => o (closedBall_subset_closedBall j u.2.2))
  simp [angularChange,e,h o,y.1,cutoffWeight,indicator_of_notMem b]

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
