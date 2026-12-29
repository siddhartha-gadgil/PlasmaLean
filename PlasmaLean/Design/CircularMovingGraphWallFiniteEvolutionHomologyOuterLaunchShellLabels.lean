/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchNonzero

/-! # Angular group actions preserving both boundaries of the shell -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}


structure Sweep (D Ω : Set Space) (R : ℝ → Space ≃ₜ Space) : Prop
    extends SmoothClock Ω R where
  compact : IsCompact (closure Ω)
  add : ∀ r s, (R r).trans (R s) = R (r+s)
  cell : ∀ r, R r '' D = D

variable {E : Set Space}

theorem local_angles (e : Plane)
    (r : RegularMove Ψ) (o : CurvedFace) (p : IsOpen Ω) (b : range (movedPoint Ψ o) ⊆ Ω) :
    ∃ R, Angular Ψ o (Ψ '' core o.R o.z) Ω e R ∧
      ∀ t s, (R t).trans (R s) = R (t+s) := by
  have a : Disjoint (Ψ ⁻¹' Ωᶜ) (range o.toTestFace.map) := by
    rw [disjoint_left]
    rintro _ hx ⟨z,rfl⟩
    exact hx (b (mem_range_self z))
  obtain ⟨P,h,f⟩ := o.angular_translation (-e) (p.isClosed_compl.preimage Ψ.continuous) a
  let R := fun t => Ψ.symm.trans ((P.homeomorph t).trans Ψ)
  have c : ContDiff ℝ 14 (fun z : ℝ × Space => R z.1 z.2) :=
    (r.smooth.of_le (by norm_num)).comp
      ((P.smooth.of_le (by norm_num)).comp
        (contDiff_fst.prodMk ((r.backward.of_le (by norm_num)).comp contDiff_snd)))
  have w (t) : (R t).symm = R (-t) := by ext1 x; rfl
  refine ⟨R,⟨SmoothClock.of_path c ?_ ?_ ?_,?_,?_⟩,?_⟩
  · ext1 x
    change Ψ (P.move 0 (Ψ.symm x)) = x
    rw [P.zero,Ψ.apply_symm_apply]
  · intro t
    rw [w]
    exact (c.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  · intro t x hx
    have i : Ψ.symm x ∈ Ψ ⁻¹' Ωᶜ := by simpa
    change Ψ (P.move t (Ψ.symm x)) = x
    rw [f t _ i,Ψ.apply_symm_apply]
  · intro t
    have l : P.Translates o (-e) := h
    change (Ψ ∘ P.move t ∘ Ψ.symm) '' _ = _
    have n : Ψ.symm '' (Ψ '' core o.R o.z) = core o.R o.z := by
      rw [← image_comp,Ψ.symm_comp_self,image_id]
    rw [image_comp,image_comp,n,l.core_image]
  · intro t z
    change Ψ (P.move (-t) (Ψ.symm (Ψ (o.toTestFace.map z)))) = _
    rw [Ψ.symm_apply_apply,h,neg_smul,smul_neg,neg_neg]
    rfl
  intro t s
  ext1 x
  change Ψ (P.move s (Ψ.symm (Ψ (P.move t (Ψ.symm x))))) = Ψ (P.move (t+s) (Ψ.symm x))
  rw [Ψ.symm_apply_apply,add_comm,P.add]

include u

theorem shell_axes :
    range (movedPoint Ψ o) ⊆ W \ closure (core v.R v.z) := by
  intro x hx
  refine ⟨moved_inside u hx,fun g => pathComponentIn_subset (v.nested g) ?_⟩
  rwa [← u.last]

theorem shell_sweep (e : Plane) :
    ∃ R, Sweep (core v.S v.w \ core v.R v.z) (W \ closure (core v.R v.z)) R ∧
      ∀ t z, (R t).symm (movedPoint Ψ o z) = movedPoint Ψ o (z + t • e) := by
  obtain ⟨R,h,a⟩ := local_angles e u.reg o (u.wall.op.sdiff isClosed_closure) (shell_axes u)
  rw [u.outer] at h
  have k := u.wall.cp.of_isClosed_subset isClosed_closure
    (closure_mono (sdiff_subset (t:=closure (core v.R v.z))))
  refine ⟨R,⟨h.toSmoothClock,k,a,?_⟩,h.labels⟩
  intro t
  obtain ⟨_,c⟩ := h.chart t
  have i : EqOn (R t) id (core v.R v.z) := fun _ j => c.fixed (fun l => l.2 (subset_closure j))
  rw [Set.image_sdiff (R t).injective,h.stable,i.image_eq,image_id]

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
