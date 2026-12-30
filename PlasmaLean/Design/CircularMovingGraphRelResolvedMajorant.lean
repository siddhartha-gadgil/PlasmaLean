/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredTen
public import PlasmaLean.Design.CircularMovingGraphRelSpatialAfterReleaseForce

/-! # Integral majorants in the physical vessel -/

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


/-- An integrable nonnegative majorant, in either choice of spatial units. -/
structure Majorant (D : Set Space) (f : Space → ℝ) (C : ℝ) : Prop where
  pos : ∀ a, 0 ≤ f a
  integrable : IntegrableOn f D
  cost : (∫ a in D, f a) ≤ C

namespace Majorant

variable {f j : Space → ℝ} {P Q : ℝ}

theorem physical (jf : Integrable f) (cf : (∫ a, f a) ≤ P) (pf : ∀ a, 0 ≤ f a) :
    Majorant D (fun a => f (Spatial.back a)) (SI.light^3*P) := by
  have h := (integrable_comp_smul_iff volume f (inv_ne_zero light_pos.ne')).mpr jf
  refine ⟨fun _ => pf _,h.integrableOn,?_⟩
  apply (setIntegral_le_integral h (ae_of_all _ fun _ => pf _)).trans
  rw [Measure.integral_comp_inv_smul_of_nonneg volume f light_pos.le]
  simpa [Space] using mul_le_mul_of_nonneg_left cf (pow_nonneg light_pos.le 3)

theorem times (h : Majorant D f P) (p : 0 ≤ K) :
    Majorant D (fun a => K*f a) (K*P) := by
  refine ⟨fun a => mul_nonneg p (h.pos a),h.integrable.const_mul K,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.cost p

theorem add (h : Majorant D f P) (k : Majorant D j Q) :
    Majorant D (fun a => f a + j a) (P+Q) := by
  refine ⟨fun a => add_nonneg (h.pos a) (k.pos a),h.integrable.add k.integrable,?_⟩
  rw [integral_add h.integrable k.integrable]
  exact add_le_add h.cost k.cost

theorem enlarge (h : Majorant D f P) (p : P ≤ Q) : Majorant D f Q :=
  ⟨h.pos,h.integrable,h.cost.trans p⟩

theorem covers (h : Majorant D f P) (pj : ∀ a, 0 ≤ j a)
    (m : AEStronglyMeasurable j (volume.restrict D)) (b : j ≤ᵐ[volume.restrict D] f) :
    Majorant D j P := by
  have c : IntegrableOn j D := h.integrable.mono' m (b.mono fun a ha => by
    rw [Real.norm_of_nonneg (pj a)]
    exact ha)
  exact ⟨pj,c,(integral_mono_ae c h.integrable b).trans h.cost⟩

theorem weak (h : Majorant D f P) {s : Space → ℝ} (k : IntegrableOn s D)
    (a : (∫ z in D, s z) = 0) (m : AEStronglyMeasurable j (volume.restrict D))
    (b : ∀ᵐ z ∂volume.restrict D, ‖j z - s z‖ ≤ f z) :
    IntegrableOn j D ∧ ‖∫ z in D, j z‖ ≤ P := by
  have i : Integrable (j-s) (volume.restrict D) :=
    h.integrable.mono' (m.sub k.aestronglyMeasurable) b
  have g : IntegrableOn j D := by simpa only [IntegrableOn,sub_add_cancel] using i.add k
  have q := norm_integral_le_of_norm_le h.integrable b
  rw [integral_sub g k,a,sub_zero] at q
  exact ⟨g,q.trans h.cost⟩

end Majorant

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
