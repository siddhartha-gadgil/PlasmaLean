/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallEvolutionGroup

/-! # Global weak evolution with full physical mass and ideal wall energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

/-- Twice the conserved energy. The subtracted mass is the auxiliary unit
shift in the graph completion. -/
def energy (z : s.V × Dilation.KineticSpace v) : ℝ :=
  ‖z.2‖^2 + (‖z.1‖^2 - ‖s.j z.1‖^2)

theorem energy_motion (a : Motion i o Ψ) (w : Dilation.KineticSpace v) :
    energy u s (s.i a,w) = ‖w‖^2 +
      wallQuadratic v H i o Ψ W (first a) (last a) (X a) (Y a) (responseMap u a) μ γ p q := by
  simp only [energy,s.norm_sq,s.lift,one_mul,add_sub_cancel_right,action_eq]

theorem kinetic_norm (hr : 0 < ρ) (hs : 0 < σ) (a : Motion i o Ψ) :
    ‖mass i o Ψ v ρ σ a‖^2 = ρ * Load.energy (Core v) (X a) +
      σ * Load.energy (Middle v) (Y a) := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖√ρ • plasmaX i o Ψ v a‖^2 + ‖√σ • plasmaY i o Ψ v a‖^2 = _
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr.le,Real.sq_sqrt hs.le]
  exact congrArg₂ (· + ·)
    (congrArg (ρ * ·) (lp_norm (mem v.dom.ci (valid a).cx.continuous)))
    (congrArg (σ * ·) (lp_norm (mem (cp_middle v) (valid a).cy.continuous)))

/-- Each state has a physical L² velocity, an energy-domain displacement, three
magnetic variations, the two divergences and the two half-order trace sequences.
The two-sided group solves the weak equation for every initial state. -/
structure Evolution where
  injective : Function.Injective s.j
  dense : DenseRange s.j
  strain : Strain u s
  normal : Normal u s
  flow : WaveGroup s.j
  conservation : ∀ z t, energy u s (flow.run t z) = energy u s z
  volume : ∀ z t, let w := flow.run t z
    ‖w.2‖^2 + strainNorm μ γ p q ‖strain.B₁ w.1‖ ‖strain.B₂ w.1‖
      ‖strain.B₃ w.1‖ ‖strain.d₁ w.1‖ ‖strain.d₂ w.1‖ ≤ energy u s z
  surface : ∀ z t, let w := flow.run t z
    ‖normal.h w.1‖^2 + ‖normal.g w.1‖^2 ≤ 4*C*μ*(energy u s z - ‖w.2‖^2)

theorem evolution (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ) : Nonempty (Evolution u s) := by
  obtain ⟨k⟩ := strain_exists u s pm pp pq pg
  obtain ⟨h⟩ := normal_exists u s pm pg
  have inj := k.injective u s hr hs
  have den := dense u s hr hs
  obtain ⟨r⟩ := group_exists inj den s.bound
  have eq (z : s.V × Dilation.KineticSpace v) (t : ℝ) : energy u s (r.run t z) = energy u s z :=
    ((r.solve z.1 z.2 (fun a => (r.run a z).1) (fun a => (r.run a z).2)).mpr
      (fun _ => rfl)).energy t
  refine ⟨inj,den,k,h,r,eq,?_,?_⟩
  · intro z t w
    rw [← eq z t]
    exact add_le_add_right (k.bound w.1) _
  intro z t w
  rw [← eq z t,energy,add_sub_cancel_left]
  exact h.bound w.1

/-- The mass densities and adiabatic exponent are free positive constants.
The same winding, pressure profiles, and conducting wall work for all of them. -/
def Dynamic : Prop :=
  ∀ γ ρ σ : ℝ, 0 < γ → 0 < ρ → 0 < σ →
    ∃ s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1, Nonempty (Evolution u s)

theorem dynamic (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) : Dynamic u := by
  intro γ ρ σ pg hr hs
  exact ⟨completion u ρ σ pg.le,evolution u _ pm pp pq pg hr hs⟩

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
