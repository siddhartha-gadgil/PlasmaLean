/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedAction
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetCells

/-! # Pointwise reduction of the three-dimensional equation to a planar probe -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel.Local.Reaction
variable (c : Coordinates) {ψ : ℝ × Space → ℝ} {j : Species.Momentum → ℝ}

abbrev LineSlots := Fin 6 → ℝ × ℝ → Space → ℝ

def raised (F : LineSlots) : Slots ℝ := fun i y => F i (c.normalPoint y.1) (c.O y.2)
def raisedField (E : ℝ × ℝ → Space) (x : Spacetime) := c.O.symm (E (c.normalPoint x))
def pair (e : ℝ) (rate : Fin 6 → ℝ → ℝ) (E B : ℝ × ℝ → Space)
    (F Q : LineSlots) (ψ : ℝ × Space → ℝ) (j : Species.Momentum → ℝ) :=
  equation masses rate (raised c F) (raised c Q)
    (kicks masses (charges e) (raisedField c E) (raisedField c B) (raised c F)) (Column.tensor ψ j)

def planeAction (e : ℝ) (rate : Fin 6 → ℝ → ℝ) (E B : ℝ × ℝ → Space)
    (F Q : LineSlots) (φ a b : ℝ × ℝ → ℝ) (f : Species.Momentum → ℝ)
    (z : ℝ × ℝ) (y : Species.Momentum) :=
  F y.1 z y.2 * f y * a z + F y.1 z y.2 * (Kinetic.velocity y 2 * f y) * b z +
    (F y.1 z y.2 * Kinetic.action e (E z) (B z) (fun i p => rate i ‖p‖) f y +
      Q y.1 z y.2 * f y) * φ z

theorem pair_integral (s : Kinetic.Probe j) (a : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (e : ℝ) (rate : Fin 6 → ℝ → ℝ) (E B : ℝ × ℝ → Space)
    (F Q : LineSlots) (i : Fin 6) (z : ℝ × ℝ) (p : Space) :
    (∫ v, pair c e rate E B F Q ψ j i (WithLp.toLp 2 (slice c z v),p)) =
      planeAction e rate E B F Q (marginal c ψ) (marginal c (component ψ (1,0)))
        (marginal c (component ψ (0,axisDir c))) (rotated c j) z (i,c.O p) := by
  have h (v : Cone.Tangent) :
      c.normalPoint (WithLp.toLp 2 (slice c z v)) = z := (slice_proj c z v).1
  let d := ((1:ℝ),Average.V (masses i) p)
  simp only [pair,tensor_equation s a,raised,raisedField,h,action_rotated c s]
  rw [integral_add
    ((slice_int c (component_cont a d) (component_compact k d) z).const_mul _)
    ((slice_int c a.continuous k z).const_mul _),integral_const_mul,integral_const_mul]
  have q := marginal_component c a k z (Average.V (masses i) p)
  rw [c.velocity] at q
  unfold marginal at q
  simp only [planeAction,marginal,d,q,Kinetic.velocity,rotated,LinearIsometryEquiv.symm_apply_apply]
  ring
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
