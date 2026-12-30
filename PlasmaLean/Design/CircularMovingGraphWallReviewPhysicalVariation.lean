/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewWorkGap
public import PlasmaLean.Design.CircularMovingGraphWallReviewOpen

/-! # Every prescribed material path has the stated physical second variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
variable {B V : Space → Space} {x : Space}

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)

variable {X Y : Space → Space} {f g : Label} {Φ : ℝ → Space ≃ₜ Space}

namespace Review
open Nonlinear

variable {Z : Space → Space} {m n : ℝ → ℝ}

/-- Actual vacuum energy on the moved open region, using every admissible
competing physical field. -/
def VacuumEnergy (D : Set Space) (V B : Space → Space) (r m : ℝ) : Prop :=
  ∃ R : Space ≃ₜ Space, (∀ x, R x = x + r • V x) ∧
    IsLeast {q | ∃ Y, Nonlinear.Allowed D R B Y ∧ Load.energy (R '' D) Y = q} m

/-- The physical potential energy. The last term is the least squared
vacuum norm on the moving gap. -/
def physical (v : TraceVacuum l j A M G F) (V : Space → Space)
    (Φ : ℝ → Space ≃ₜ Space) (μ p q γ : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((∫ x in core v.R v.z, relativeMaterial V (advected v.F Φ r) (concentration Φ r)
      (μ*p) γ r x) +
    (∫ x in core v.S v.w \ closure (core v.R v.z), material V v.G (μ*q) γ r x) + m r)/(2*μ)



include u

theorem vacuum_energy {r a : ℝ} (s : tsupport V ⊆ W)
    (h : MinimumAt W (W \ core v.S v.w) V (H+v.correction.Y) r a) :
    VacuumEnergy (W \ closure (core v.S v.w)) V (H+v.correction.Y) r a := by
  obtain ⟨R,hR,c,_,p,_,_,z,m,e,l⟩ := h
  have k := u.wall.cp.of_isClosed_subset (isClosed_tsupport V) (s.trans subset_closure)
  have fx : EqOn R id (tsupport V)ᶜ := by
    intro x hx
    rw [hR,image_eq_zero_of_notMem_tsupport hx,smul_zero,add_zero]
    rfl
  have w := Audit.compact_chart k s fx c p
  exact ⟨R,hR,moved_least (Audit.vacuum_open_side u) (outer_side u).md
    (delete_sheet o u.ref.oo u.reg u.outer) (open_closure o u.ref.oo u.outer u.wall.op)
    w.1 z m e l⟩

/-- Both ambient extensions and the flow are quantified universally.
The vacuum energy is specified by an independent constrained minimum on
each moved open gap. No regularity in time is assumed for the minimum. -/
theorem material_path (pm : 0 < μ) (d : PlasmaMotion i o Ψ f g X Y)
    (cx : ContDiff ℝ 2 X) (cv : ContDiff ℝ 2 V) (s : tsupport V ⊆ W)
    (e : ∀ x ∈ closure (core v.S v.w), V =ᶠ[𝓝 x] Y)
    (cz : ContDiff ℝ 2 Z) (kz : HasCompactSupport Z)
    (eq : ∀ x ∈ closure (core v.R v.z), Z =ᶠ[𝓝 x] X-V)
    (sol : Follows Z Φ)
    (min : ∀ᶠ r in 𝓝 (0:ℝ), VacuumEnergy (W \ closure (core v.S v.w)) V (H+v.correction.Y) r (m r))
    {T : ShellL2 (W \ core v.S v.w)} (resp : WallResponse v H W g T)
    {γ : ℝ} (pg : 1 < γ) :
    let P := physical v V Φ μ p q γ m
    Tendsto (fun r => 2*(P r - P 0)/r^2) (𝓝[≠] (0:ℝ))
      (𝓝 (wallQuadratic v H i o Ψ W f g X Y T μ γ p q)) := by
  obtain ⟨Θ,⟨_,_,_,a,_,variation⟩,rate⟩ := generator u pm d cx cv s e cz kz eq
  have same := Follows.unique cz kz
    (show Follows Z Θ from ⟨a.start,Eventually.of_forall rate⟩) sol
  obtain ⟨n,_,mn,lim⟩ := (variation T resp γ pg).1

  have h : n =ᶠ[𝓝 0] m := by
    filter_upwards [mn,min] with r t b
    obtain ⟨R,hR,k⟩ := vacuum_energy u s t
    obtain ⟨S,hS,j⟩ := b
    have eq : R = S := Homeomorph.ext fun x => (hR x).trans (hS x).symm
    subst S
    exact k.unique j
  have pth : potential v V Φ μ p q γ m = physical v V Φ μ p q γ m := by
    funext r
    unfold potential physical
    rw [setIntegral_congr_set (delete_sheet (Q := core v.S v.w) i u.ref.oi u.reg u.inner)]
  have z := (potential_congr v V μ p q γ same h).trans (EventuallyEq.of_eq pth)
  apply lim.congr'
  filter_upwards [z.filter_mono nhdsWithin_le_nhds] with r hr
  change 2*(potential v V Θ μ p q γ n r - potential v V Θ μ p q γ n 0)/r^2 = _
  rw [hr,z.self_of_nhds]

end Review

end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
