/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelIsotropicPacket

/-! # Spherical source coefficients for the physical controller -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column Pulse.Discrepancy.Exterior


variable {b : Calibrated} {s : Sensors} {P : Parameters} {Q : ℝ}
    {u : Fin 6 → Space → ℝ} {V : ℝ → Cell}

structure Coeff (f : ℝ → Space → ℝ) : Prop where
  regular : Regular f
  radial : Invariant f

namespace Coeff

variable {f g : ℝ → Space → ℝ}

theorem scalar {a : ℝ → ℝ} (c : Continuous a) : Coeff (fun t _ => a t) :=
  ⟨Regular.time c,fun _ _ _ _ _ => rfl⟩

theorem zero : Coeff (fun _ _ => 0) := scalar continuous_const

theorem add (a : Coeff f) (c : Coeff g) : Coeff (fun t x => f t x + g t x) :=
  ⟨a.regular.add c.regular,fun t h x y j => congrArg₂ (· + ·)
    (a.radial t h x y j) (c.radial t h x y j)⟩

theorem mul (a : Coeff f) (c : Coeff g) : Coeff (fun t x => f t x * g t x) :=
  ⟨a.regular.mul c.regular,fun t h x y j => congrArg₂ (· * ·)
    (a.radial t h x y j) (c.radial t h x y j)⟩

theorem profile {m z : ℝ} (a : Rel.Profile m z) :
    Coeff (fun _ => a.density) :=
  ⟨Regular.space (a.window.smooth.of_le (by simp)),fun _ _ => a.window.radial⟩

end Coeff

structure Windows (s : Sensors) : Prop where
  fast : Coeff (fun _ => s.w.χ)
  outer : Coeff (fun _ => s.v.χ)

theorem windows (M : ℝ) (p : 0 ≤ M) (R : ℝ) (h : Collision.A + 7000 ≤ R) :
    Windows (Sensors.radial M p R h) :=
  ⟨⟨Regular.space ((Transfer.Window.fast_smooth M p).of_le (by simp)),
    fun _ _ => Transfer.Window.fast_radial M p⟩,
   ⟨Regular.space ((Transfer.Window.outer_smooth M p R).of_le (by simp)),
    fun _ _ => Transfer.Window.outer_radial M p R⟩⟩

namespace Track
variable (r : Track b s P Q u V)
include r

theorem rate {a : Transfer.Block} (g : Transfer.Rate a 1) :
    Coeff (fun t _ => g.val t (V t)) :=
  Coeff.scalar (g.joint.comp (continuous_id.prodMk r.cont))

theorem number (w : Transfer.Window) (i : Fin 6) :
    Coeff (fun t _ => w.number i (V t)) :=
  Coeff.scalar ((w.number_reg b i).joint.comp (continuous_id.prodMk r.cont))

theorem gate : Coeff (fun t _ => (s.theta b).value t (V t)) :=
  Coeff.scalar ((s.theta b).joint.comp (continuous_id.prodMk r.cont))

theorem recover {A L : ℝ → Space → ℝ} {i : Fin 6}
    (a : Coeff A) (l : Coeff L)
    (e : ∀ t ∈ Ioo (0:ℝ) 10,
      ∀ᵐ x, flow b s P V t (i,x) = A t x - L t x * V t (i,x)) :
    ∃ F, Packet V i F ∧ Invariant F :=
  ⟨_,r.solve_slot a.regular l.regular e,linear_invariant a.radial l.radial (r.invariant i)⟩

end Track

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
