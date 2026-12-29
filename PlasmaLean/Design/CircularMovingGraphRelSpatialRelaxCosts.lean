/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialRelaxBudget

/-! # Area bounds for the force, advection and source terms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open MaxwellGroup Column

open scoped ContDiff ENNReal
namespace Relaxation

open Rel.Kernel.Local.Reaction Rel.Transfer Rel.Average Sample Transport
open Conduction.Transit.Heat

variable {a h : Space → ℝ} {B M t : ℝ} {i : Fin 6}

variable {τ b c ε tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9} {P : Parameters}
    {P₀ R N Q L C Λ : ℝ} {s : Sensors} {α : Fin 6 → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s (fun i z => α i/z^3) d.W C Λ tol)

open CollarEnergy

def actualField (t : ℝ) := Conduction.Transit.Heat.fields (r.run.run 0).u₀ (d.H ∘ Dilation.back Λ) r.run.J t

def flowPrice (e G M B D Y : ℝ) (i : Fin 6) :=
  volume.real (closedBall (0:Space) Y) * (M * (B * D * (price e G i + 1)))

variable {r} {V₀ E₀ G Y D J : ℝ}

theorem Budget.motion (j : Budget r V₀ E₀) (ht : t ∈ Icc (0:ℝ) 10)
    (q : Probe a B) (pb : 0 ≤ B) (k : Probe h D) (pd : 0 ≤ D)
    (sub : tsupport a ⊆ collar d.v Λ 23) (u : tsupport h ⊆ closedBall 0 Y)
    (g : LaunchCap.Bounds d.v d.H G) (pm : 0 ≤ P.A+10*N) (i : Fin 6) :
    ‖∫ z, Conduction.Transit.Heat.motion (chargeUnit ε) (actualField r t)
      r.cells (trial i a h) t z‖ ≤
      flowPrice (chargeUnit ε) G (P.A+10*N) B D Y i * (2*V₀ + E₀) * Λ^2 := by
  have pg := price_nonneg (chargeUnit ε) i g.pos
  refine j.bound ht (by unfold flowPrice; positivity) ?_ ?_
  · intro z hz
    rw [motion_eq q.smooth k.smooth ht,sample]
    apply integral_eq_zero_of_ae
    filter_upwards with p
    rw [term_outside _ _ _ _ _ (mt (@sub z) hz),mul_zero]
    rfl
  intro z
  rw [motion_eq q.smooth k.smooth ht]
  have gv : ‖(actualField r t z).2‖ ≤ G := g.incident _
  have v (p : Space) := term_bound q k pb pd (chargeUnit ε) i z p gv
  have e (p : Space) (hp : Y < ‖p‖) : term (chargeUnit ε) i a h z (actualField r t z) p = 0 :=
    term_large _ _ _ _ _ (fun f => hp.not_ge (mem_closedBall_zero_iff.mp (u f)))
  refine (sample_bound (r.traces.box t z) i v e).trans ?_
  change volume.real (closedBall (0:Space) Y) * ((P.A+10*N) *
    (B*D*(price (chargeUnit ε) G i+1)*(1+‖wave r t z‖))) ≤ _
  unfold flowPrice
  exact le_of_eq (by ring)

def sourcePrice (B J D Y : ℝ) :=
  B * (volume.real (closedBall (0:Space) Y) * (J * D))

theorem Budget.source (j : Budget r V₀ E₀) (ht : t ∈ Icc (0:ℝ) 10)
    (q : Probe a B) (pb : 0 ≤ B) (k : Probe h D) (pd : 0 ≤ D)
    (sub : tsupport a ⊆ collar d.v Λ 23) (u : tsupport h ⊆ closedBall 0 Y)
    (pj : 0 ≤ J) (cap : ∀ x, ∀ᵐ p ∂Species.μ, ‖rawLaw d.a.p P (r.cells t x) p‖ ≤ J)
    (i : Fin 6) :
    ‖reactions d.a.p P r.cells (trial i a h) t‖ ≤ sourcePrice B J D Y * V₀ * Λ^2 := by
  have ps : 0 ≤ sourcePrice B J D Y := by unfold sourcePrice; positivity
  unfold reactions
  refine (support_bound (K:=sourcePrice B J D Y) (collar_compact d.v j.size 23) ?_ ?_).trans ?_
  · intro z hz
    rw [cell_test ht,image_eq_zero_of_notMem_tsupport (mt (@sub z) hz),zero_mul]
  · intro z
    rw [cell_test ht,norm_mul]
    refine mul_le_mul (q.value z) (bound_integral ?_ ?_) (norm_nonneg _) pb
    · filter_upwards [species_ae (cap z) i] with p hp
      rw [norm_mul]
      exact mul_le_mul hp (k.value _) (norm_nonneg _) pj
    intro p hp
    have l : p ∉ tsupport h := fun f => hp.not_ge (mem_closedBall_zero_iff.mp (u f))
    rw [image_eq_zero_of_notMem_tsupport l,mul_zero]
  rw [mul_comm (volume.real _),mul_assoc]
  exact mul_le_mul_of_nonneg_left j.measure ps

end Relaxation
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
