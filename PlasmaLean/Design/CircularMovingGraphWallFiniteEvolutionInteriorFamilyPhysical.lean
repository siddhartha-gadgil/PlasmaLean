/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyRecover

/-! # Physical Eulerian variables on and off the moving patch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable {C τ L : ℝ} {r : 0 < R}

/-- Actual density relative to launch, velocity and magnetic field,
encoded in the same coordinates as the Cauchy system. -/
def physical (B : Space → Space) (P : ℝ → Space ≃ₜ Space) (t : ℝ) (x : Space) :=
  pack (density (P t) x) (spatialVelocity P t x) (pushField (P t) B x)

theorem pack_read (z : State) : pack (number z) (flow z) (flux z) = z := by
  ext i
  rcases i with i | i | i
  · cases i
    change 1 + z den - 1 = z den
    ring
  · rfl
  rfl

variable {P : ℝ → Space ≃ₜ Space} {K : Set Space}

theorem physical_on (pt : 0 < τ) (h : Patch Ω K P (Icc 0 τ))
    (f : Follows Ω (Icc 0 τ) P (U u))
    (s : System Ω (Icc 0 τ) B μ p ρ γ (N u) (U u) (G u))
    (ht : t ∈ Icc 0 τ) : EqOn (physical B P t) (u t) Ω := by
  intro x hx
  have q := left_mem_Icc.mpr pt.le
  rw [physical,← s.density_eq h f ht hx (convex_Icc _ _) q,f.spatial h ht hx,
    ← s.magnetic_eq h f ht hx (convex_Icc _ _) q]
  exact pack_read _

theorem physical_off (q : 0 < τ) (h : Patch Ω K P (Icc 0 τ))
    (ht : t ∈ Icc 0 τ) (x : Space) (hx : x ∉ K) :
    physical B P t x = quiet B t x := by
  rw [physical,h.density_outside ht hx,spatialVelocity,Function.comp_apply,
    h.label_outside ht hx,h.velocity_outside ht (uniqueDiffOn_Icc q t ht) hx,
    h.push_outside ht hx]
  rfl

theorem identify (gas : Gas μ p ρ γ) (s : Side Ω B)
    (r : 0 < R) (m : closedBall a (5*R) ⊆ Ω) (q : τ ∈ Ioo 0 T)
    (l : tsupport V ⊆ ball a R)
    (sol : Solves (matrix μ p ρ γ (cutoff a r)) (initial a r V B) T u)
    (w : ∀ t ∈ Icc 0 τ, ∀ x ∈ ball a (3*R),
      |u t x den| ≤ 1/4 ∧ ((∀ y ∈ closedBall x R, V y = 0) → u t x = quiet B t x)) :
    ∃ P, Cell Ω B P μ p ρ γ (Icc 0 τ) ∧ Material.velocity P 0 = V ∧
      ∀ t ∈ Icc 0 τ, EqOn (physical B P t) (u t) (ball a (3*R)) ∧
        EqOn (physical B P t) (quiet B t) (closedBall a (2*R))ᶜ := by
  have e := local_velocity r q.2 l sol (fun t ht x hx => (w t ht x hx).2)
  have j : ball a (3*R) ⊆ closedBall a (4*R) :=
    (ball_subset_ball (by linarith : 3*R ≤ 4*R)).trans ball_subset_closedBall
  have g := j.trans ((closedBall_subset_closedBall (by linarith : 4*R ≤ 5*R)).trans m)
  obtain ⟨S,P,h,b⟩ := e.flow isCompact_Icc
  have y := system_on gas q.1 q.2 sol
    (fun _ hx => (cutoff a r).one_of_mem_closedBall (j hx))
    (fun _ hx => s.div _ (g hx)) ((initial_eq a r V B).mono j)
    (fun t ht x hx => (w t ht x hx).1) h b
  have z := left_mem_Icc.mpr q.1.le
  have d := uniqueDiffOn_Icc q.1
  refine ⟨P,y.cell h b (convex_Icc _ _) z d g s.cp,?_,?_⟩
  · funext x
    by_cases hx : x ∈ ball a (3*R)
    · rw [b _ z _ hx,h.start,Homeomorph.refl_apply,id_eq,U,sol.initial,
        initial_eq a r V B (j hx)]
      rfl
    have l' := l.trans (ball_subset_ball (by linarith : R ≤ 3*R))
    rw [h.velocity_outside z (d _ z) (fun i => hx (h.sub i)),
      image_eq_zero_of_notMem_tsupport (fun i => hx (l' i))]
  intro t ht
  have v := physical_on q.1 h b y ht
  refine ⟨v,?_⟩
  intro x hx
  by_cases n : x ∈ ball a (3*R)
  · exact (v n).trans ((w _ ht _ n).2 fun _ hy =>
      image_eq_zero_of_notMem_tsupport (fun i => (Cone.between n hx hy).2 (l i)))
  exact physical_off q.1 h ht x (fun i => n (h.sub i))

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
